#!/usr/bin/env bash
# Shared host/cgroup CPU & RAM resource detection for Helix GC verification
# and test scripts. Source this file after setting `ROOT`:
#   source "$ROOT/scripts/helix-host-resources.sh"
#
# Probes host physical resources and walks both cgroup v2 (unified hierarchy via
# `/proc/self/cgroup`) and cgroup v1 (`cpu`, `cpu,cpuacct`, `memory`) ancestor
# chains to capture nested container/systemd/Kubernetes quotas. All default job
# calculations strictly floor at 1 on small-RAM CI runners and scale up to
# 196+ GiB multi-socket servers.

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
              local c=$(( (10#$q + 10#$p - 1) / 10#$p ))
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
            local c=$(( (10#$q1 + 10#$p1 - 1) / 10#$p1 ))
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

helix_detect_effective_cpus() {
  local host_cpu
  host_cpu="$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || printf '%s' "${NUMBER_OF_PROCESSORS:-1}")"
  case "$host_cpu" in ''|*[!0-9]*|??????????*) host_cpu=1 ;; esac
  host_cpu=$((10#$host_cpu))
  [[ "$host_cpu" -lt 1 ]] && host_cpu=1

  local cg_cpu=0
  local v2_rel="" v1_cpu_rel=""
  if [[ -r /proc/self/cgroup ]]; then
    local _id _ctrls _path
    while IFS=: read -r _id _ctrls _path; do
      if [[ "$_id" == "0" && -z "$_ctrls" && -n "$_path" ]]; then
        v2_rel="$_path"
      elif [[ ",$_ctrls," == *",cpu,"* && -n "$_path" ]]; then
        v1_cpu_rel="$_path"
      fi
    done < /proc/self/cgroup
  fi

  # Walk cgroup v2 ancestor chain from leaf to mount root.
  if [[ -n "$v2_rel" && -d /sys/fs/cgroup ]]; then
    local cur_p="$v2_rel"
    local _depth=0
    while [[ "$_depth" -lt 32 ]]; do
      local f="/sys/fs/cgroup${cur_p%/}/cpu.max"
      cg_cpu="$(_helix_clamp_cg_v2_cpu_file "$f" "$cg_cpu")"
      [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
      cur_p="${cur_p%/*}"
      [[ -z "$cur_p" ]] && cur_p="/"
      _depth=$((_depth + 1))
    done
  fi
  cg_cpu="$(_helix_clamp_cg_v2_cpu_file /sys/fs/cgroup/cpu.max "$cg_cpu")"

  # Probe cgroup v1 (`cpu` and co-mounted `cpu,cpuacct`), leaf-to-root if present.
  local v1_base
  for v1_base in /sys/fs/cgroup/cpu /sys/fs/cgroup/cpu,cpuacct; do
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

  if [[ "$cg_cpu" -ge 1 && "$cg_cpu" -lt "$host_cpu" ]]; then
    host_cpu="$cg_cpu"
  fi
  echo "$host_cpu"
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

  local v2_rel="" v1_mem_rel=""
  if [[ -r /proc/self/cgroup ]]; then
    local _id _ctrls _path
    while IFS=: read -r _id _ctrls _path; do
      if [[ "$_id" == "0" && -z "$_ctrls" && -n "$_path" ]]; then
        v2_rel="$_path"
      elif [[ ",$_ctrls," == *",memory,"* && -n "$_path" ]]; then
        v1_mem_rel="$_path"
      fi
    done < /proc/self/cgroup
  fi

  # Walk cgroup v2 ancestor chain from leaf to mount root.
  if [[ -n "$v2_rel" && -d /sys/fs/cgroup ]]; then
    local cur_p="$v2_rel"
    local _depth=0
    while [[ "$_depth" -lt 32 ]]; do
      mem_mib="$(_helix_clamp_cg_mem_file "/sys/fs/cgroup${cur_p%/}/memory.max" "$mem_mib")"
      [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
      cur_p="${cur_p%/*}"
      [[ -z "$cur_p" ]] && cur_p="/"
      _depth=$((_depth + 1))
    done
  fi
  mem_mib="$(_helix_clamp_cg_mem_file /sys/fs/cgroup/memory.max "$mem_mib")"

  # Walk cgroup v1 memory hierarchy if mounted.
  if [[ -d /sys/fs/cgroup/memory ]]; then
    if [[ -n "$v1_mem_rel" && -d "/sys/fs/cgroup/memory${v1_mem_rel%/}" ]]; then
      local cur_p="$v1_mem_rel"
      local _depth=0
      while [[ "$_depth" -lt 32 ]]; do
        mem_mib="$(_helix_clamp_cg_mem_file "/sys/fs/cgroup/memory${cur_p%/}/memory.limit_in_bytes" "$mem_mib")"
        [[ "$cur_p" == "/" || "$cur_p" == "" ]] && break
        cur_p="${cur_p%/*}"
        [[ -z "$cur_p" ]] && cur_p="/"
        _depth=$((_depth + 1))
      done
    fi
    mem_mib="$(_helix_clamp_cg_mem_file /sys/fs/cgroup/memory/memory.limit_in_bytes "$mem_mib")"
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

