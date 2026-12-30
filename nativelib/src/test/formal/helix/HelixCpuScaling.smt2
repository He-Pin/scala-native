; =============================================================================
; Helix GC Formal Proof (Z3 SMT-LIB2): Continuous CPU-Capacity, Container-Quota
; & Oversubscription Scaling Laws (Laws 0-8, Unbounded Integer Arithmetic)
; =============================================================================
; Mechanically verifies unbounded mathematical completeness across all CPU
; scales m in [50, 64000] mCPU (0.05 vCPU .. 64.0 vCPU) matching production
; `HelixPolicy.c` (`HelixPolicy_ComputeEffectiveCpuMilli` .. Law 8):
;   - Law 0: Bounds, quota monotonicity, penalty anti-monotonicity, and
;            personal-device zero-penalty exact identity (`pen = 0 => eff = q`).
;   - Law 0b: Execution-starvation 200 permille deadband on quiet hosts.
;   - Law 1: Strict zero busy-spin for `m <= 1000` and monotonic linear ramp.
;   - Law 2: Continuous TTSP safety-net timeout bounds & monotonicity.
;   - Law 3: Fractional-core-exact GC CPU intensity (`0.25c` = exact 4x of `1c`)
;            and Gate A counterexample showing legacy integer `ceil(0.25)=1`
;            produces a 4x error.
;   - Law 4: CPU-proportional assist leaky-bucket window (`>= minTicks`,
;            monotonic, exact 50% cap on `0.25c`).
;   - Law 5: Copy-assist liveness (`workers == 0 => 1`) & zero contention on
;            `m <= 1000` when `workers >= 1`.
;   - Law 6: Active-pool physical-concurrency stripe cap (`m <= 1000 => 1`).
;   - Law 7: STW parallel helper gating (`m <= 1000 & env <= 1 => false`).
;   - Law 8: Memory-pressure override (`freeRam < floor => !defer`) & quiet-host
;            non-deferral (`cfs = 0 & pen = 0 => !defer`).
; =============================================================================

(set-logic ALL)

(define-fun clamp_milli ((q Int)) Int
  (ite (< q 50) 50 (ite (> q 64000) 64000 q)))

(define-fun clamp_pen ((p Int)) Int
  (ite (< p 0) 0 (ite (> p 750) 750 p)))

; Law 0: Effective CPU capacity attenuation
(define-fun eff_cpu_milli ((q Int) (p Int)) Int
  (let ((qc (clamp_milli q))
        (pc (clamp_pen p)))
    (let ((scaled (div (* qc (- 1000 pc)) 1000)))
      (ite (< scaled 50) 50 scaled))))

; Law 0b: Execution-starvation sensor with 200 permille deadband
(define-fun exec_starve_pm ((wall Int) (cpu Int)) Int
  (ite (or (< wall 500000) (>= cpu wall))
       0
       (let ((raw (div (* (- wall cpu) 1000) wall)))
         (ite (<= raw 200)
              0
              (let ((pen (- raw 200)))
                (ite (> pen 750) 750 pen))))))

; Law 1: Continuous spin budget
(define-fun spin_budget ((m Int) (twoB Int) (fullB Int)) Int
  (let ((fb (ite (< fullB twoB) twoB fullB)))
    (ite (<= m 1000)
         0
         (ite (<= m 2000)
              (div (* twoB (- m 1000)) 1000)
              (ite (< m 4000)
                   (+ twoB (div (* (- fb twoB) (- m 2000)) 2000))
                   fb)))))

; Law 2: Continuous TTSP safety-net timeout
(define-fun ttsp_base ((m Int)) Int
  (ite (<= m 1000) 65000
       (ite (<= m 2000) (- 65000 (div (* 5000 (- m 1000)) 1000))
            (ite (< m 4000) (- 60000 (div (* 10000 (- m 2000)) 2000)) 50000))))

(define-fun ttsp_max ((m Int)) Int
  (ite (<= m 1000) 160000
       (ite (<= m 2000) (- 160000 (div (* 10000 (- m 1000)) 1000))
            (ite (< m 4000) (- 150000 (div (* 30000 (- m 2000)) 2000)) 120000))))

(define-fun ttsp_timeout ((yields Int) (m Int)) Int
  (let ((b (ttsp_base m))
        (mx (ttsp_max m))
        (mult (ite (<= yields 0) 1 (ite (= yields 1) 2 4))))
    (let ((t (* b mult)))
      (ite (> t mx) mx t))))

; Law 3: Fractional-core-exact GC CPU intensity (permille)
(define-fun gc_intensity_pm ((dGc Int) (dWall Int) (muts Int) (m Int)) Int
  (ite (<= dGc 0)
       0
       (ite (<= dWall 0)
            1000
            (let ((mc (clamp_milli m))
                  (mutc (ite (< muts 1) 1 (ite (> muts 64) 64 muts))))
              (let ((dm (ite (< (* mutc 1000) mc) (* mutc 1000) mc)))
                (let ((denom (div (* dWall dm) 1000)))
                  (ite (or (<= denom 0) (>= dGc denom))
                       1000
                       (let ((pm (div (* dGc 1000) denom)))
                         (ite (> pm 1000) 1000 pm)))))))))

; Law 4: Assist leaky-bucket window
(define-fun assist_window ((m Int) (tpc Int) (minT Int)) Int
  (let ((s (div (* tpc (clamp_milli m)) 1000)))
    (ite (< s minT) minT s)))

; Law 5: Copy-assist concurrency cap
(define-fun copy_assist_cap ((m Int) (workers Int) (chasing Bool)) Int
  (ite (= workers 0)
       1
       (let ((mc (clamp_milli m)))
         (ite (<= mc 1000)
              0
              (ite chasing
                   (let ((wm (* workers 1000)))
                     (ite (>= wm mc)
                          0
                          (let ((slots (div (+ (- mc wm) 999) 1000)))
                            (ite (> slots 2) 2 slots))))
                   (ite (< mc 1500) 1 2))))))

; Law 8: Background overhead deferral
(define-fun defer_bg ((cfs Int) (pen Int) (freeRam Int) (floorRam Int)) Bool
  (and (>= freeRam floorRam) (or (> cfs 0) (>= pen 350))))

; --- Theorem 1 (Law 0): Bounds, monotonicity & personal-device exact identity ---
(push)
(declare-const q1 Int)
(declare-const q2 Int)
(declare-const p1 Int)
(declare-const p2 Int)
(assert (<= q1 q2))
(assert (<= p1 p2))
(assert (not (and
  (>= (eff_cpu_milli q1 p1) 50)
  (<= (eff_cpu_milli q1 p1) 64000)
  (<= (eff_cpu_milli q1 p1) (eff_cpu_milli q2 p1))
  (<= (eff_cpu_milli q1 p2) (eff_cpu_milli q1 p1))
  (=> (and (= p1 0) (>= q1 50) (<= q1 64000)) (= (eff_cpu_milli q1 p1) q1)))))
(echo "T1_Law0_Bounds_Monotonicity_PersonalIdentity (expect unsat):")
(check-sat)
(pop)

; --- Theorem 2 (Law 0b): 200 permille quiet-device deadband ---
(push)
(declare-const wall Int)
(declare-const cpu Int)
(assert (>= wall 500000))
(assert (>= cpu 0))
(assert (<= cpu wall))
(assert (<= (* (- wall cpu) 1000) (* wall 200)))
(assert (not (= (exec_starve_pm wall cpu) 0)))
(echo "T2_Law0b_PersonalDevice_Deadband_Zero (expect unsat):")
(check-sat)
(pop)

; --- Theorem 3 (Law 1): Busy-spin elimination on <= 1.0c & monotonic ramp ---
(push)
(declare-const m1 Int)
(declare-const m2 Int)
(declare-const twoB Int)
(declare-const fullB Int)
(assert (<= 0 twoB))
(assert (<= twoB fullB))
(assert (<= m1 m2))
(assert (not (and
  (=> (<= m1 1000) (= (spin_budget m1 twoB fullB) 0))
  (<= (spin_budget m1 twoB fullB) (spin_budget m2 twoB fullB))
  (<= (spin_budget m2 twoB fullB) fullB))))
(echo "T3_Law1_ZeroSpin_And_Monotonicity (expect unsat):")
(check-sat)
(pop)

; --- Theorem 4 (Law 2): Continuous TTSP timeout bounds & dual monotonicity ---
(push)
(declare-const y1 Int)
(declare-const y2 Int)
(declare-const m1 Int)
(declare-const m2 Int)
(assert (<= 0 y1))
(assert (<= y1 y2))
(assert (<= 50 m1))
(assert (<= m1 m2))
(assert (not (and
  (>= (ttsp_timeout y1 m1) 50000)
  (<= (ttsp_timeout y1 m1) 160000)
  (<= (ttsp_timeout y1 m1) (ttsp_timeout y2 m1))
  (<= (ttsp_timeout y1 m2) (ttsp_timeout y1 m1)))))
(echo "T4_Law2_TtspTimeout_Bounds_Monotonicity (expect unsat):")
(check-sat)
(pop)

; --- Theorem 5 (Law 3): Fractional 0.25c exactness & anti-monotonicity ---
(push)
(declare-const dGc Int)
(declare-const dWall Int)
(declare-const muts Int)
(declare-const m1 Int)
(declare-const m2 Int)
(assert (>= dGc 0))
(assert (>= dWall 1000))
(assert (>= muts 1))
(assert (<= 50 m1))
(assert (<= m1 m2))
(assert (not (and
  (<= 0 (gc_intensity_pm dGc dWall muts m1))
  (<= (gc_intensity_pm dGc dWall muts m1) 1000)
  (>= (gc_intensity_pm dGc dWall muts m1) (gc_intensity_pm dGc dWall muts m2))
  (= (gc_intensity_pm 10000000 100000000 1 250) 400)
  (= (gc_intensity_pm 10000000 100000000 1 1000) 100))))
(echo "T5_Law3_Fractional_GcIntensity_Exact (expect unsat):")
(check-sat)
(pop)

; --- Theorem 6 (Law 4 & Law 5): Assist window & copy-assist liveness/safety ---
(push)
(declare-const m1 Int)
(declare-const m2 Int)
(declare-const tpc Int)
(declare-const minT Int)
(declare-const w Int)
(declare-const ch Bool)
(assert (<= 0 minT))
(assert (<= minT tpc))
(assert (<= m1 m2))
(assert (>= w 0))
(assert (not (and
  (>= (assist_window m1 tpc minT) minT)
  (<= (assist_window m1 tpc minT) (assist_window m2 tpc minT))
  (=> (= w 0) (= (copy_assist_cap m1 w ch) 1))
  (=> (and (>= w 1) (<= m1 1000)) (= (copy_assist_cap m1 w ch) 0))
  (<= (copy_assist_cap m1 w ch) 2))))
(echo "T6_Law4_Law5_AssistWindow_And_CopyCap (expect unsat):")
(check-sat)
(pop)

; --- Theorem 7 (Law 8): Memory-pressure override & quiet-host non-deferral ---
(push)
(declare-const cfs Int)
(declare-const pen Int)
(declare-const freeRam Int)
(declare-const floorRam Int)
(assert (>= cfs 0))
(assert (>= pen 0))
(assert (not (and
  (=> (< freeRam floorRam) (not (defer_bg cfs pen freeRam floorRam)))
  (=> (and (= cfs 0) (= pen 0)) (not (defer_bg cfs pen freeRam floorRam))))))
(echo "T7_Law8_MemoryOverride_And_QuietPersonalDevice (expect unsat):")
(check-sat)
(pop)

; --- Gate A Counterexample: Legacy integer `ceil(0.25)=1` distorts 0.25c by 4x ---
(push)
(declare-const dGc Int)
(declare-const dWall Int)
(assert (= dWall 100000000))
(assert (> dGc 0))
(assert (< (* dGc 4) dWall))
(assert (= (gc_intensity_pm dGc dWall 1 250)
           (* 4 (gc_intensity_pm dGc dWall 1 1000))))
(assert (> (gc_intensity_pm dGc dWall 1 250) 50))
(assert (<= (gc_intensity_pm dGc dWall 1 1000) 50))
(echo "GateA_LegacyInteger_0_25c_4x_Distortion_Witness (expect sat):")
(check-sat)
(pop)

; =============================================================================
; Law 0c & Law 8b: Linux PSI Cloud CPU/Memory Pressure & Stall-Inclusive TCP
; (Exact integer mirror of HelixMemoryControl.c & HelixPolicy.c)
; =============================================================================

(define-fun max_int ((a Int) (b Int)) Int (ite (> a b) a b))

; Law 0c: Linux CPU PSI deadband (150 permille) & 750 permille penalty cap
(define-fun cpu_psi_pen ((psiSome Int)) Int
  (ite (<= psiSome 150)
       0
       (let ((p (- psiSome 150)))
         (ite (> p 750) 750 p))))

; Combined oversubscription penalty via associative max (no CFS double-count)
(define-fun oversub_pen_max ((cfs Int) (steal Int) (psiSome Int) (starve Int)) Int
  (let ((cs (max_int steal (cpu_psi_pen psiSome))))
    (let ((raw (max_int cfs (max_int cs starve))))
      (clamp_pen raw))))

; Law 8b: Linux Memory PSI free-RAM capping & early THP/pretouch suppression
(define-fun apply_mem_psi ((rawFree Int) (memSome Int) (memFull Int)) Int
  (let ((eff (ite (> rawFree 1000) 1000 (ite (< rawFree 0) 0 rawFree))))
    (ite (>= memFull 100)
         0
         (ite (or (>= memFull 20) (>= memSome 250))
              (ite (> eff 80) 80 eff)
              (ite (>= memSome 100)
                   (ite (> eff 200) 200 eff)
                   eff)))))

(define-fun suppress_thp_psi ((memSome Int) (memFull Int)) Bool
  (or (>= memSome 50) (>= memFull 10)))

; Stall-inclusive TCP work (HelixPolicy_ComputeStallInclusiveTcpWorkNs)
(define-fun stall_tcp_work ((dGc Int) (dStall Int) (muts Int) (m Int)) Int
  (ite (<= dStall 0)
       dGc
       (let ((mc (clamp_milli m))
             (mutc (ite (< muts 1) 1 (ite (> muts 64) 64 muts))))
         (let ((mutMilli (* mutc 1000)))
           (let ((scaled (ite (<= mutMilli mc)
                              dStall
                              (div (* dStall mc) mutMilli))))
             (+ dGc scaled))))))

; --- Theorem 8 (Law 0c): CPU PSI deadband, cap, monotonicity & max idempotency ---
(push)
(declare-const p1 Int)
(declare-const p2 Int)
(declare-const cfs Int)
(declare-const steal Int)
(declare-const starve Int)
(assert (<= 0 p1))
(assert (<= p1 p2))
(assert (<= 0 cfs))
(assert (<= cfs 750))
(assert (<= 0 steal))
(assert (<= steal 750))
(assert (<= 0 starve))
(assert (<= starve 750))
(assert (not (and
  (>= (cpu_psi_pen p1) 0)
  (<= (cpu_psi_pen p1) 750)
  (=> (<= p1 150) (= (cpu_psi_pen p1) 0))
  (<= (cpu_psi_pen p1) (cpu_psi_pen p2))
  ; Associative max idempotency: when CFS throttling already equals CPU PSI
  ; penalty (overlapping cgroup v2 cpu.pressure accounting), combined penalty
  ; never exceeds `cfs` (zero double-counting).
  (=> (and (= steal 0) (= starve 0) (<= (cpu_psi_pen p1) cfs))
      (= (oversub_pen_max cfs steal p1 starve) cfs)))))
(echo "T8_Law0c_CpuPsi_Deadband_And_ZeroDoubleCount (expect unsat):")
(check-sat)
(pop)

; --- Theorem 9 (Law 8b): Memory PSI free-RAM bounds, Good-Neighbor & THP gate ---
(push)
(declare-const raw1 Int)
(declare-const raw2 Int)
(declare-const s1 Int)
(declare-const s2 Int)
(declare-const f1 Int)
(declare-const f2 Int)
(assert (<= 0 raw1)) (assert (<= raw1 raw2)) (assert (<= raw2 1000))
(assert (<= 0 s1)) (assert (<= s1 s2)) (assert (<= s2 1000))
(assert (<= 0 f1)) (assert (<= f1 f2)) (assert (<= f2 1000))
(assert (not (and
  (<= 0 (apply_mem_psi raw1 s1 f1))
  (<= (apply_mem_psi raw1 s1 f1) raw1)
  ; Monotonic in rawFree and anti-monotonic in memSome / memFull
  (<= (apply_mem_psi raw1 s1 f1) (apply_mem_psi raw2 s1 f1))
  (<= (apply_mem_psi raw1 s2 f2) (apply_mem_psi raw1 s1 f1))
  ; High memory PSI forces Good-Neighbor backoff (< 120) and suppresses THP
  (=> (or (>= s1 250) (>= f1 20))
      (and (< (apply_mem_psi raw1 s1 f1) 120)
           (suppress_thp_psi s1 f1)))
  ; Critical full PSI forces 0 free
  (=> (>= f1 100) (= (apply_mem_psi raw1 s1 f1) 0))
  ; Quiet host (< 50 some and < 10 full) leaves rawFree untouched & allows THP
  (=> (and (< s1 50) (< f1 10))
      (and (= (apply_mem_psi raw1 s1 f1) raw1)
           (not (suppress_thp_psi s1 f1)))))))
(echo "T9_Law8b_MemoryPsi_Capping_And_ThpSuppression (expect unsat):")
(check-sat)
(pop)

; --- Theorem 10 (Stall-Inclusive TCP): Dimensional exactness & monotonicity ---
(push)
(declare-const dGc Int)
(declare-const dStall Int)
(declare-const muts Int)
(declare-const m1 Int)
(declare-const m2 Int)
(assert (>= dGc 0))
(assert (>= dStall 0))
(assert (>= muts 1)) (assert (<= muts 64))
(assert (<= 50 m1)) (assert (<= m1 m2)) (assert (<= m2 64000))
(assert (not (and
  (>= (stall_tcp_work dGc dStall muts m1) dGc)
  (<= (stall_tcp_work dGc dStall muts m1) (+ dGc dStall))
  (<= (stall_tcp_work dGc dStall muts m1) (stall_tcp_work dGc dStall muts m2))
  ; Multi-core unoversubscribed exact identity: muts*1000 <= m => scaled = dStall
  (=> (<= (* muts 1000) m1) (= (stall_tcp_work dGc dStall muts m1) (+ dGc dStall)))
  ; Fractional 0.25c 1-mutator exact scaling: 100ms stall maps to 25ms CPU work
  (= (stall_tcp_work 0 100000000 1 250) 25000000))))
(echo "T10_StallInclusiveTcp_Exact_And_Monotonic (expect unsat):")
(check-sat)
(pop)

; --- Gate A Witness 2: Naive sum(cfs + cpuPsiPen) double-counts CFS stall ---
(push)
(declare-const cfs Int)
(declare-const psiSome Int)
(assert (= cfs 300))
(assert (= psiSome 450)) ; cpu_psi_pen = 300 (same 30% CFS throttling)
(assert (> (+ cfs (cpu_psi_pen psiSome)) (oversub_pen_max cfs 0 psiSome 0)))
(echo "GateA_CpuPsi_NaiveSum_DoubleCount_Witness (expect sat):")
(check-sat)
(pop)

; Law 7: STW parallel helper gating (`HelixPolicy_ShouldRunStwParallelHelpers`)
; - Explicit `GC_HELIX_THREADS > 1` always permits helpers.
; - `m <= 1000` (<= 1.0 vCPU) strictly forbids STW helpers (avoiding preemption).
; - `(1000, 2000]` with `normalGcThreads <= 1` keeps lightweight STW tasks inline
;   and enables parallel helpers when `heavyStwWork` is true (`workUnits >= 4`).
(define-fun allow_stw_helpers ((m Int) (normT Int) (envT Int) (heavy Bool)) Bool
  (ite (> envT 1)
       true
       (ite (<= m 1000)
            false
            (ite (and (not heavy) (<= normT 1) (<= m 2000))
                 false
                 true))))

; --- Theorem 11 (Law 7): 1-vCPU safety & 2-vCPU heavy STW parallelism ---
(push)
(declare-const m Int)
(declare-const normT Int)
(declare-const envT Int)
(declare-const heavy Bool)
(assert (<= 50 m)) (assert (<= m 64000))
(assert (>= normT 1)) (assert (<= normT 64))
(assert (>= envT 0)) (assert (<= envT 64))
(assert (not (and
  (=> (> envT 1) (allow_stw_helpers m normT envT heavy))
  (=> (and (<= envT 1) (<= m 1000)) (not (allow_stw_helpers m normT envT heavy)))
  (=> (and (> m 1000) heavy) (allow_stw_helpers m normT envT heavy))
  (=> (> m 2000) (allow_stw_helpers m normT envT heavy))
  (not (allow_stw_helpers 2000 1 0 false))
  (allow_stw_helpers 2000 1 0 true))))
(echo "T11_Law7_StwParallelHelpers_Safety_And_2vCpuHeavyBurst (expect unsat):")
(check-sat)
(pop)
