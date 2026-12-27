#!/usr/bin/env bash
# Shared host/cgroup CPU, RAM & linker-hygiene utilities for Helix GC
# verification, test, and benchmark scripts. Source this file after setting
# `ROOT`:
#   source "$ROOT/scripts/helix-host-resources.sh"
#
# Probes host physical resources and walks both cgroup v2 (unified hierarchy via
# `/proc/self/cgroup`) and cgroup v1 (`cpu`, `cpu,cpuacct`, `cpuset`, `memory`)
# ancestor chains to capture nested container/systemd/Kubernetes quotas:
# - Distinguishes instantaneous `cpuset` parallelism from sustained CFS bandwidth
#   quota (`floor(quota / period)`, never `ceil`, preventing throttling jitter on
#   fractional quotas such as `1.5` cores -> `1`).
# - Flags `burst_unbounded` containers where multiple host cores are visible
#   without a CFS CPU quota ceiling.
# - All default job calculations strictly floor at 1 on small-RAM CI runners and
#   scale smoothly up to 196+ GiB multi-socket servers.

helix_bytes_to_mib() {
  awk -v b="$1" 'BEGIN {
    if (b ~ /^[0-9]+$/ && (b + 0) > 0) {
      m = int((b + 0) / 1048576)
      if (m > 1073741824) m = 1073741824
      printf "%.0f\n", m
    } else {
      print 0
    }
  }'
}

# Parse a Linux CPU range list (e.g. "0-3,8,10-11" -> 7). Prints 0 if empty/invalid.
_helix_count_cpulist() {
  awk -v s="${1:-}" 'BEGIN {
    gsub(/[[:space:]]/, "", s)
    if (s == "") { print 0; exit }
    n = split(s, parts, ",")
    tot = 0
    for (i = 1; i <= n; i++) {
      p = parts[i]
      if (p ~ /^[0-9]+$/) {
        tot += 1
      } else if (p ~ /^[0-9]+-[0-9]+$/) {
        split(p, ab, "-")
        a = ab[1] + 0
        b = ab[2] + 0
        if (b < a) { print 0; exit }
        tot += (b - a + 1)
      } else {
        print 0
        exit
      }
    }
    print tot
  }'
}

_helix_clamp_cg_v2_cpu_file() {
  local f="$1" cur="$2"
  [[ -r "$f" ]] || { echo "$cur"; return 0; }
  local q="" p=""
  read -r q p < "$f" 2>/dev/null || true
  if [[ "${q:-max}" != "max" ]]; then
    case "$q" in
      ''|*[!0-9]*|??????????*) ;;
      *)
        case "$p" in
          ''|*[!0-9]*|??????????*) ;;
          *)
            if [[ "$((10#$q))" -gt 0 && "$((10#$p))" -gt 0 ]]; then
              # Strict integer floor(quota / period) (clamped >= 1 for sub-1-core
              # quotas) so fractional quotas (e.g. 150000/100000 = 1.5 cores) do
              # not oversubscribe and trigger periodic CFS throttling stalls.
              local c=$(( 10#$q / 10#$p ))
              [[ "$c" -lt 1 ]] && c=1
              if [[ "$cur" -eq 0 || "$c" -lt "$cur" ]]; then
                cur="$c"
              fi
            fi
            ;;
        esac
        ;;
    esac
  fi
  echo "$cur"
}

_helix_clamp_cg_v1_cpu_dir() {
  local dir="$1" cur="$2"
  [[ -r "$dir/cpu.cfs_quota_us" && -r "$dir/cpu.cfs_period_us" ]] || { echo "$cur"; return 0; }
  local q1="" p1=""
  q1="$(tr -d '[:space:]' < "$dir/cpu.cfs_quota_us" 2>/dev/null || true)"
  p1="$(tr -d '[:space:]' < "$dir/cpu.cfs_period_us" 2>/dev/null || true)"
  case "$q1" in
    ''|-*|*[!0-9]*|??????????*) ;;
    *)
      case "$p1" in
        ''|*[!0-9]*|??????????*) ;;
        *)
          if [[ "$((10#$q1))" -gt 0 && "$((10#$p1))" -gt 0 ]]; then
            local c=$(( 10#$q1 / 10#$p1 ))
            [[ "$c" -lt 1 ]] && c=1
            if [[ "$cur" -eq 0 || "$c" -lt "$cur" ]]; then
              cur="$c"
            fi
          fi
          ;;
      esac
      ;;
  esac
  echo "$cur"
}

_helix_clamp_cg_mem_file() {
  local f="$1" cur_mib="$2"
  [[ -r "$f" ]] || { echo "$cur_mib"; return 0; }
  local cg_v cg_mib
  cg_v="$(tr -d '[:space:]' < "$f" 2>/dev/null || true)"
  if [[ -n "$cg_v" && "$cg_v" != "max" ]]; then
    cg_mib="$(helix_bytes_to_mib "$cg_v")"
    case "$cg_mib" in
      ''|*[!0-9]*) ;;
      *)
        if [[ "$cg_mib" -gt 0 && "$cg_mib" -lt "$cur_mib" ]]; then
          cur_mib="$cg_mib"
        fi
        ;;
    esac
  fi
  echo "$cur_mib"
}

# Detect instantaneous usable logical CPU parallelism (OS logical cores clamped
# by Linux `/proc/self/status` `Cpus_allowed_list` and cgroup `cpuset.cpus`).
helix_detect_cpuset_parallelism() {
  local host_cpu="${HELIX_HOST_LOGICAL_CPUS_OVERRIDE:-}"
  if [[ -z "$host_cpu" ]]; then
    host_cpu="$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || printf '%s' "${NUMBER_OF_PROCESSORS:-1}")"
  fi
  case "$host_cpu" in ''|*[!0-9]*|??????????*) host_cpu=1 ;; esac
  host_cpu=$((10#$host_cpu))
  [[ "$host_cpu" -lt 1 ]] && host_cpu=1

  local proc_status="${HELIX_PROC_STATUS_FILE:-/proc/self/status}"
  if [[ -r "$proc_status" ]]; then
    local allowed_list
    allowed_list="$(awk -F: '/^Cpus_allowed_list:/ { gsub(/[[:space:]]/, "", $2); print $2; exit }' "$proc_status" 2>/dev/null || true)"
    if [[ -n "$allowed_list" ]]; then
      local allowed_cnt
      allowed_cnt="$(_helix_count_cpulist "$allowed_list")"
      if [[ "$allowed_cnt" -ge 1 && "$allowed_cnt" -lt "$host_cpu" ]]; then
        host_cpu="$allowed_cnt"
      fi
    fi
  fi

  local cg_root="${HELIX_CG_ROOT:-/sys/fs/cgroup}"
  local proc_cg="${HELIX_PROC_CGROUP_FILE:-/proc/self/cgroup}"
  local v2_rel="" v1_cpuset_rel=""
  if [[ -r "$proc_cg" ]]; then
    local _id _ctrls _path
    while IFS=: read -r _id _ctrls _path; do
      if [[ "$_id" == "0" && -z "$_ctrls" && -n "$_path" ]]; then
        v2_rel="$_path"
      elif [[ ",$_ctrls," == *",cpuset,"* && -n "$_path" ]]; then
        v1_cpuset_rel="$_path"
      fi
    done < "$proc_cg"
  fi
  local cs_file
  for cs_file in \
    "${cg_root}${v2_rel%/}/cpuset.cpus.effective" \
    "${cg_root}${v2_rel%/}/cpuset.cpus" \
    "${cg_root}/cpuset${v1_cpuset_rel%/}/cpuset.effective_cpus" \
    "${cg_root}/cpuset${v1_cpuset_rel%/}/cpuset.cpus"; do
    if [[ -r "$cs_file" ]]; then
      local cs_raw cs_cnt
      cs_raw="$(tr -d '[:space:]' < "$cs_file" 2>/dev/null || true)"
      if [[ -n "$cs_raw" ]]; then
        cs_cnt="$(_helix_count_cpulist "$cs_raw")"
        if [[ "$cs_cnt" -ge 1 && "$cs_cnt" -lt "$host_cpu" ]]; then
          host_cpu="$cs_cnt"
        fi
      fi
    fi
  done

  echo "$host_cpu"
}

# Detect sustained cgroup CFS CPU quota using integer floor(quota / period).
# Prints 0 when no finite cgroup CPU quota is configured (`max` / `-1`).
helix_detect_cpu_quota_floor() {
  local cg_cpu=0
  local cg_root="${HELIX_CG_ROOT:-/sys/fs/cgroup}"
  local proc_cg="${HELIX_PROC_CGROUP_FILE:-/proc/self/cgroup}"
  local v2_rel="" v1_cpu_rel=""
  if [[ -r "$proc_cg" ]]; then
    local _id _ctrls _path
    while IFS=: read -r _id _ctrls _path; do
      if [[ "$_id" == "0" && -z "$_ctrls" && -n "$_path" ]]; then
        v2_rel="$_path"
      elif [[ ",$_ctrls," == *",cpu,"* && -n "$_path" ]]; then
        v1_cpu_rel="$_path"
      fi
    done < "$proc_cg"
  fi

  # Walk cgroup v2 ancestor chain from leaf to mount root.
  if [[ -n "$v2_rel" && -d "$cg_root" ]]; then
    local cur_p="$v2_rel"
    local _depth=0
    while [[ "$_depth" -lt 32 ]]; do
      local f="${cg_root}${cur_p%/}/cpu.max"
      cg_cpu="$(_helix_clamp_cg_v2_cpu_file "$f" "$cg_cpu")"
      [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
      cur_p="${cur_p%/*}"
      [[ -z "$cur_p" ]] && cur_p="/"
      _depth=$((_depth + 1))
    done
  fi
  cg_cpu="$(_helix_clamp_cg_v2_cpu_file "$cg_root/cpu.max" "$cg_cpu")"

  # Probe cgroup v1 (`cpu` and co-mounted `cpu,cpuacct`), leaf-to-root if present.
  local v1_base
  for v1_base in "$cg_root/cpu" "$cg_root/cpu,cpuacct"; do
    if [[ -d "$v1_base" ]]; then
      if [[ -n "$v1_cpu_rel" && -d "${v1_base}${v1_cpu_rel%/}" ]]; then
        local cur_p="$v1_cpu_rel"
        local _depth=0
        while [[ "$_depth" -lt 32 ]]; do
          cg_cpu="$(_helix_clamp_cg_v1_cpu_dir "${v1_base}${cur_p%/}" "$cg_cpu")"
          [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
          cur_p="${cur_p%/*}"
          [[ -z "$cur_p" ]] && cur_p="/"
          _depth=$((_depth + 1))
        done
      fi
      cg_cpu="$(_helix_clamp_cg_v1_cpu_dir "$v1_base" "$cg_cpu")"
    fi
  done

  echo "$cg_cpu"
}

# Prints 1 when running inside a container (positive container marker or runtime
# cgroup segment — never bare-metal systemd `user.slice`) with >1 visible CPUs
# and no finite CFS bandwidth quota (`quota_floor == 0`), else 0.
helix_detect_burst_unbounded() {
  local par qfloor
  par="$(helix_detect_cpuset_parallelism)"
  qfloor="$(helix_detect_cpu_quota_floor)"
  if [[ "$qfloor" -ne 0 || "$par" -le 1 ]]; then
    echo 0
    return 0
  fi
  local proc_cg="${HELIX_PROC_CGROUP_FILE:-/proc/self/cgroup}"
  local markers_spec="${HELIX_CONTAINER_MARKERS_OVERRIDE:-/.dockerenv:/run/.containerenv}"
  local in_container=0
  if [[ "$markers_spec" != "none" ]]; then
    local _old_ifs="$IFS"
    local _m
    IFS=:
    for _m in $markers_spec; do
      if [[ -n "$_m" && -f "$_m" ]]; then
        in_container=1
        break
      fi
    done
    IFS="$_old_ifs"
  fi
  if [[ "$in_container" -eq 0 && -r "$proc_cg" ]]; then
    local _id _ctrls _path
    while IFS=: read -r _id _ctrls _path; do
      if [[ -n "$_path" && "$_path" != *.service && "$_path" != *.SERVICE ]] && printf '%s\n' "$_path" | grep -Eiq '/(kubepods|docker|containerd|crio|cri-containerd|libpod|podman|lxc|ecs|buildkit|actions_job)([/.-]|$)'; then
        in_container=1
        break
      fi
    done < "$proc_cg"
  fi
  echo "$in_container"
}

helix_detect_effective_cpus() {
  local par qfloor
  par="$(helix_detect_cpuset_parallelism)"
  qfloor="$(helix_detect_cpu_quota_floor)"
  if [[ "$qfloor" -ge 1 && "$qfloor" -lt "$par" ]]; then
    par="$qfloor"
  fi
  [[ "$par" -lt 1 ]] && par=1
  echo "$par"
}

helix_detect_perf_cores() {
  local eff_cpu="${1:-4}"
  case "$eff_cpu" in ''|*[!0-9]*|??????????*) eff_cpu=1 ;; esac
  eff_cpu=$((10#$eff_cpu))
  [[ "$eff_cpu" -lt 1 ]] && eff_cpu=1
  local pcores
  pcores="$(sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || sysctl -n hw.physicalcpu 2>/dev/null || echo "$eff_cpu")"
  case "$pcores" in ''|*[!0-9]*|??????????*) pcores="$eff_cpu" ;; esac
  pcores=$((10#$pcores))
  [[ "$pcores" -gt "$eff_cpu" ]] && pcores="$eff_cpu"
  [[ "$pcores" -lt 1 ]] && pcores=1
  echo "$pcores"
}

helix_detect_effective_mem_gib() {
  local mem_mib=0
  local mem_b=""
  mem_b="$(sysctl -n hw.memsize 2>/dev/null || sysctl -n hw.physmem 2>/dev/null || true)"
  if [[ -n "$mem_b" ]]; then
    mem_mib="$(helix_bytes_to_mib "$mem_b")"
  elif [[ -r /proc/meminfo ]]; then
    mem_mib="$(awk '/^MemTotal:/ { printf "%.0f\n", int($2 / 1024); exit }' /proc/meminfo 2>/dev/null || echo 0)"
  elif command -v powershell.exe >/dev/null 2>&1; then
    mem_b="$(powershell.exe -NoProfile -Command '(Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory' 2>/dev/null | tr -d '\r\n[:space:]' || true)"
    [[ -n "$mem_b" ]] && mem_mib="$(helix_bytes_to_mib "$mem_b")"
  fi
  case "$mem_mib" in ''|*[!0-9]*) mem_mib=0 ;; esac
  if [[ "$mem_mib" -le 0 ]]; then
    # Conservative fallback when OS RAM probe is unavailable.
    mem_mib=4096
  fi

  local cg_root="${HELIX_CG_ROOT:-/sys/fs/cgroup}"
  local proc_cg="${HELIX_PROC_CGROUP_FILE:-/proc/self/cgroup}"
  local v2_rel="" v1_mem_rel=""
  if [[ -r "$proc_cg" ]]; then
    local _id _ctrls _path
    while IFS=: read -r _id _ctrls _path; do
      if [[ "$_id" == "0" && -z "$_ctrls" && -n "$_path" ]]; then
        v2_rel="$_path"
      elif [[ ",$_ctrls," == *",memory,"* && -n "$_path" ]]; then
        v1_mem_rel="$_path"
      fi
    done < "$proc_cg"
  fi

  # Walk cgroup v2 ancestor chain from leaf to mount root.
  if [[ -n "$v2_rel" && -d "$cg_root" ]]; then
    local cur_p="$v2_rel"
    local _depth=0
    while [[ "$_depth" -lt 32 ]]; do
      mem_mib="$(_helix_clamp_cg_mem_file "${cg_root}${cur_p%/}/memory.max" "$mem_mib")"
      [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
      cur_p="${cur_p%/*}"
      [[ -z "$cur_p" ]] && cur_p="/"
      _depth=$((_depth + 1))
    done
  fi
  mem_mib="$(_helix_clamp_cg_mem_file "$cg_root/memory.max" "$mem_mib")"

  # Walk cgroup v1 memory hierarchy if mounted.
  if [[ -d "$cg_root/memory" ]]; then
    if [[ -n "$v1_mem_rel" && -d "$cg_root/memory${v1_mem_rel%/}" ]]; then
      local cur_p="$v1_mem_rel"
      local _depth=0
      while [[ "$_depth" -lt 32 ]]; do
        mem_mib="$(_helix_clamp_cg_mem_file "$cg_root/memory${cur_p%/}/memory.limit_in_bytes" "$mem_mib")"
        [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
        cur_p="${cur_p%/*}"
        [[ -z "$cur_p" ]] && cur_p="/"
        _depth=$((_depth + 1))
      done
    fi
    mem_mib="$(_helix_clamp_cg_mem_file "$cg_root/memory/memory.limit_in_bytes" "$mem_mib")"
  fi

  # Conservative GiB floor with small 192 MiB tolerance for Linux kernel
  # reserved pages on nominal 2/4/8/16/196 GiB VMs (never rounds up x.5 GiB).
  local gib=$(( (mem_mib + 192) / 1024 ))
  [[ "$gib" -lt 1 ]] && gib=1

  if [[ "${HELIX_MEM_LIMIT_GIB+x}" == "x" ]]; then
    case "$HELIX_MEM_LIMIT_GIB" in
      ''|*[!0-9]*|????????*)
        echo "ERROR: HELIX_MEM_LIMIT_GIB must be an integer in 1..1048576, got '$HELIX_MEM_LIMIT_GIB'." >&2
        return 2
        ;;
    esac
    local cap=$((10#$HELIX_MEM_LIMIT_GIB))
    if [[ "$cap" -lt 1 || "$cap" -gt 1048576 ]]; then
      echo "ERROR: HELIX_MEM_LIMIT_GIB must be in 1..1048576, got '$HELIX_MEM_LIMIT_GIB'." >&2
      return 2
    fi
    if [[ "$cap" -lt "$gib" ]]; then
      gib="$cap"
    fi
  fi
  echo "$gib"
}

# Compute RAM- and CPU-bounded default concurrency (strict floor = 1).
# Usage: helix_calc_ram_jobs <eff_cpus> <mem_gib> <gib_per_job> <max_cap>
helix_calc_ram_jobs() {
  local eff_cpus="${1:-1}"
  local mem_gib="${2:-1}"
  local gib_per_job="${3:-1}"
  local max_cap="${4:-1}"
  case "$eff_cpus" in ''|*[!0-9]*|??????????*) eff_cpus=1 ;; esac
  case "$mem_gib" in ''|*[!0-9]*|??????????*) mem_gib=1 ;; esac
  case "$gib_per_job" in ''|*[!0-9]*|??????????*) gib_per_job=1 ;; esac
  case "$max_cap" in ''|*[!0-9]*|??????????*) max_cap=1 ;; esac
  eff_cpus=$((10#$eff_cpus))
  mem_gib=$((10#$mem_gib))
  gib_per_job=$((10#$gib_per_job))
  max_cap=$((10#$max_cap))
  [[ "$eff_cpus" -lt 1 ]] && eff_cpus=1
  [[ "$mem_gib" -lt 1 ]] && mem_gib=1
  [[ "$gib_per_job" -lt 1 ]] && gib_per_job=1
  [[ "$max_cap" -lt 1 ]] && max_cap=1
  local by_ram=$(( mem_gib / gib_per_job ))
  [[ "$by_ram" -lt 1 ]] && by_ram=1
  local jobs="$eff_cpus"
  [[ "$jobs" -gt "$by_ram" ]] && jobs="$by_ram"
  [[ "$jobs" -gt "$max_cap" ]] && jobs="$max_cap"
  [[ "$jobs" -lt 1 ]] && jobs=1
  echo "$jobs"
}

# Zero-tolerance linker diagnostic gate: fails closed (`return 1`) if any
# anchored `ld` / `ld64` / `ld.lld` / `ld.bfd` / `ld.gold` / `lld(-link)` /
# `collect2` / MSVC `LINK` warning was emitted during linking (where `-Werror`
# only covers compilation), without false-positiving on compiler warnings.
helix_check_linker_warnings() {
  local log_file="${1:-}"
  local label="${2:-link}"
  [[ -n "$log_file" && -f "$log_file" ]] || return 0
  if grep -Eiq '(^|[[:space:]/\\])(ld|ld64(\.lld)?|ld\.lld|ld\.bfd|ld\.gold|lld(-link)?|collect2|LINK)(\.exe)?[[:space:]]*:[[:space:]]*warning([[:space:]:]|$)' "$log_file"; then
    echo "FAIL [Linker Warning Gate ($label)]: zero-tolerance linker warning detected:" >&2
    cat "$log_file" >&2
    return 1
  fi
  return 0
}

# Normalize host OS across Linux, macOS (Darwin), and Windows (MSYS2/MinGW/Cygwin).
helix_detect_os() {
  case "$(uname -s 2>/dev/null || echo unknown)" in
    Linux*) echo "linux" ;;
    Darwin*) echo "darwin" ;;
    MINGW*|MSYS*|CYGWIN*) echo "windows" ;;
    *) echo "other" ;;
  esac
}

# Locate Python 3 across Linux, macOS, and Windows (where `python` may be Python 3).
helix_detect_python() {
  local cand
  for cand in "${PYTHON:-}" python3 python; do
    [[ -n "$cand" ]] || continue
    if command -v "$cand" >/dev/null 2>&1; then
      if "$cand" -c 'import sys; raise SystemExit(0 if sys.version_info[0] >= 3 else 1)' >/dev/null 2>&1; then
        command -v "$cand"
        return 0
      fi
    fi
  done
  return 1
}

# Locate Clang across Linux (PATH + /usr/lib/llvm-*), macOS (PATH + Homebrew), and Windows.
helix_detect_clang() {
  local cand
  for cand in \
    "${CC:-}" \
    clang-18 clang-17 clang-16 clang \
    /opt/homebrew/opt/llvm/bin/clang \
    /usr/local/opt/llvm/bin/clang \
    /usr/lib/llvm-18/bin/clang \
    /usr/lib/llvm-17/bin/clang \
    /usr/lib/llvm-16/bin/clang; do
    [[ -n "$cand" ]] || continue
    if command -v "$cand" >/dev/null 2>&1; then
      if "$cand" --version 2>/dev/null | grep -qi clang; then
        command -v "$cand"
        return 0
      fi
    elif [[ -x "$cand" ]]; then
      if "$cand" --version 2>/dev/null | grep -qi clang; then
        echo "$cand"
        return 0
      fi
    fi
  done
  return 1
}

# Merge `key=value` into a colon-separated sanitizer option string (ASAN_OPTIONS /
# TSAN_OPTIONS) only when `key=` is not already explicitly specified by caller.
helix_merge_san_opt() {
  local cur="$1"
  local key="$2"
  local val="$3"
  case ":${cur}:" in
    *":${key}="*) echo "$cur" ;;
    *)
      if [[ -n "$cur" ]]; then
        echo "${key}=${val}:${cur}"
      else
        echo "${key}=${val}"
      fi
      ;;
  esac
}
