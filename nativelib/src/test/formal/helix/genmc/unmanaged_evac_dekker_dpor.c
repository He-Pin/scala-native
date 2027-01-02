/*
 * Helix GC Layer-6 Weak-Memory Microkernel #48 (GenMC RC11 / ARMv8):
 * Unmanaged FFI Step-1 Evacuation (`scalanative_GC_helix_pin_raw_ptr` /
 * `scalanative_GC_pin_scoped`) vs Finish-Young / Finish-Group STW Reclamation
 * `seq_cst` Dekker Quiescence Handshake (`HelixBarrier.c` + `HelixYoungGC.c` +
 * `HelixOldEvac.c`)
 *
 * Models an Unmanaged registered mutator (`currentMutatorThread != NULL`,
 * `state == GC_MutatorThreadState_Unmanaged`, NOT stopped by STW) attempting a
 * Step-1 CSet evacuation concurrently with Finish-Young / Finish-Group STW:
 *
 *   - Unmanaged thread (T1):
 *       1. `unmanagedEvacInFlight++` (`seq_cst`)
 *       2. If `!HelixSynchronizer_stopThreads` (`seq_cst`):
 *            - Atomically installs forwarding `fwdInstalled = 1` (`acq_rel`)
 *            - Copies child pointer into To-Space `toSpaceCopyChild = FROM_OBJ`
 *            - Publishes `globalQueueHasCopy = 1` (`release`) directly into
 *              global `youngWorkQueue` / `oldLvbCopyQueue` (never thread-local
 *              `youngLvbBuf` / `oldLvbBuf`)
 *       3. `unmanagedEvacInFlight--` (`release`)
 *
 *   - STW Coordinator (T2, Finish-Young / Finish-Group STW):
 *       1. `HelixSynchronizer_stopThreads = 1` (`seq_cst`)
 *       2. `HelixHeap_WaitUnmanagedEvacQuiesceSTW`: waits until
 *          `unmanagedEvacInFlight == 0` (`seq_cst`)
 *       3. Drains global queue: if `globalQueueHasCopy == 1` (`acquire`),
 *          scans & updates `toSpaceCopyChild = HEALED_OBJ`
 *       4. Frees From-Space (`fromSpaceFreed = 1`)
 *
 * Safety invariant verified across EVERY RC11 & ARMv8 interleaving:
 *   Whenever `fwdInstalled == 1` (the Unmanaged thread won evacuation and
 *   published a To-Space copy), `toSpaceCopyChild` MUST be `HEALED_OBJ`
 *   before From-Space is freed (zero unscanned To-Space UAF / dangling child
 *   pointers, zero data races on thread-local buffers).
 *
 * Negative Self-Test (`-DHELIX_GENMC_BROKEN_MODEL=1`):
 *   Omits the `unmanagedEvacInFlight` Dekker gate (the `e45b3a9c5` bug): STW
 *   drains the empty global queue and frees From-Space after T1 wins
 *   `fwdInstalled = 1` and before T1 publishes `globalQueueHasCopy = 1` ->
 *   dangling `FROM_OBJ` left in `toSpaceCopyChild` -> GenMC MUST reject!
 */

#ifdef NDEBUG
#error "GenMC verification kernel must not be compiled with -DNDEBUG"
#endif

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>

enum { OBJ_NONE = 0, FROM_OBJ = 1, HEALED_OBJ = 2 };

static atomic_int g_stopThreads;
static atomic_uint g_unmanagedEvacInFlight;
static atomic_int g_fwdInstalled;
static atomic_int g_globalQueueHasCopy;
static atomic_int g_fromSpaceFreed;
static int g_toSpaceCopyChild; // non-atomic To-Space object field

static void *unmanagedPinEvacThread(void *arg) {
    (void)arg;
#ifndef HELIX_GENMC_BROKEN_MODEL
    atomic_fetch_add_explicit(&g_unmanagedEvacInFlight, 1U,
                              memory_order_seq_cst);
    if (!atomic_load_explicit(&g_stopThreads, memory_order_seq_cst)) {
        g_toSpaceCopyChild = FROM_OBJ;
        atomic_store_explicit(&g_fwdInstalled, 1, memory_order_release);
        atomic_store_explicit(&g_globalQueueHasCopy, 1, memory_order_release);
    }
    atomic_fetch_sub_explicit(&g_unmanagedEvacInFlight, 1U,
                              memory_order_release);
#else
    // Broken: no `unmanagedEvacInFlight` Dekker gate against Finish STW.
    g_toSpaceCopyChild = FROM_OBJ;
    atomic_store_explicit(&g_fwdInstalled, 1, memory_order_release);
    atomic_store_explicit(&g_globalQueueHasCopy, 1, memory_order_release);
#endif
    return NULL;
}

static void *finishStwCoordinator(void *arg) {
    (void)arg;
    atomic_store_explicit(&g_stopThreads, 1, memory_order_seq_cst);
#ifndef HELIX_GENMC_BROKEN_MODEL
    while (atomic_load_explicit(&g_unmanagedEvacInFlight,
                                memory_order_seq_cst) != 0U) {
        // Bounded single-shot spin in DPOR model.
    }
#endif
    if (atomic_load_explicit(&g_globalQueueHasCopy, memory_order_acquire) !=
        0) {
        // Drain To-Space copy and self-heal child slot.
        if (g_toSpaceCopyChild == FROM_OBJ) {
            g_toSpaceCopyChild = HEALED_OBJ;
        }
    }
    // Reclaim From-Space: any forwarded To-Space copy MUST already be healed.
    atomic_store_explicit(&g_fromSpaceFreed, 1, memory_order_release);
    if (atomic_load_explicit(&g_fwdInstalled, memory_order_acquire) != 0) {
        assert(g_toSpaceCopyChild == HEALED_OBJ);
    }
    return NULL;
}

int main(void) {
    atomic_init(&g_stopThreads, 0);
    atomic_init(&g_unmanagedEvacInFlight, 0U);
    atomic_init(&g_fwdInstalled, 0);
    atomic_init(&g_globalQueueHasCopy, 0);
    atomic_init(&g_fromSpaceFreed, 0);
    g_toSpaceCopyChild = OBJ_NONE;

    pthread_t t1, t2;
    pthread_create(&t1, NULL, unmanagedPinEvacThread, NULL);
    pthread_create(&t2, NULL, finishStwCoordinator, NULL);
    pthread_join(t1, NULL);
    pthread_join(t2, NULL);

    if (atomic_load_explicit(&g_fwdInstalled, memory_order_acquire) != 0) {
        assert(g_toSpaceCopyChild == HEALED_OBJ);
    }
    return 0;
}
