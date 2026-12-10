#!/usr/bin/env bash
# How many heap allocations does a phase of a variant actually do? This answers that exactly, by
# counting calls under `valgrind --tool=callgrind` instead of reading the generated C.
#
# Reading the C is what this script exists to replace. `.lake/build/ir/**/*.c` is full of
# `lean_is_exclusive` branches, and seeing one is not evidence that the fast side of it was taken:
# which side runs depends on the reference count at that moment. The hand-written arena of
# `Bench/Churn.lean` was called in place on that reading, and it allocated on every delete and
# every reuse, because the test ran while the array still held the record. A count of calls found
# it. So count the calls.
#
# Call counts, not instructions. `scripts/check-reuse.sh` and the CI gate measure `Ir`, which is
# the right quantity for "how much work", but an allocation is small in it: `churn-gen` at
# n = 100000 spends 25.6e6 of its 461e6 instructions inside `lean_alloc_small_object_core`, 18
# instructions a call, which is the same order as what an unrelated code change moves `Ir` by.
# Callgrind's `calls=` entries are the number itself, so "1 per operation" and "0 per operation"
# are 100000 apart and cannot be confused with each other or with anything else.
#
# What it counts, as the names exist in this binary (checked against the callgrind output; Lean
# 4.x with mimalloc). There is no `lean_alloc_small_object` symbol: in `lean.h` it is a
# `static inline` that calls `lean_alloc_small_object_core` for every object up to
# `MI_SMALL_SIZE_MAX` and `mi_malloc` directly above it, so `_core` is entered once per small
# object and none is missed:
#
#   small   lean_alloc_small_object_core   every object up to the small allocator's size class:
#                                          store records, `Option`s, boxed `UInt64`s, cons cells.
#                                          This is the headline count and the one the budget
#                                          checks default to.
#   large   lean_alloc_object              an object too big for that class; goes to `mi_malloc`.
#   grow    mi_malloc, minus the calls      the big blocks: `lean_copy_expand_array` doubling an
#           made by lean_alloc_object       `Array`, string and byte-array copies. An `Array` of
#                                          10^5 words is one of these, not 10^5 of the above.
#   free_obj  lean_free_object             the matching frees,
#   dec_cold  lean_dec_ref_cold            a refcount reaching zero out of line, and
#   mi_free   mi_free                      every block handed back.
#
# Small and large are worth keeping apart because they scale differently: `grow` counts doublings,
# so it is logarithmic in `n` and three orders of magnitude below the rest -- `churn-gen` at
# n = 100000 grows 60 blocks over `startup`'s 21747, `churn-arena` 30 and `churn-null` 24 -- while
# `small` is what goes up one per operation when an in-place update is lost. A phase that
# allocates "once" and a phase that allocates "per element" are told apart in the `small` column.
#
# Absolute counts include the Lean runtime's own start-up: the `startup` variant, which runs no
# workload, measures 344033 small, 68820 large and 21747 grown, and that constant does not depend
# on `n`. It is most of a small `n`'s total, and it cancels out of every difference this script
# takes, which is why `--phases`, `--minus` and `--diff` are the modes to read; a single absolute
# count is only good against another absolute count from here.
#
# `n` should be 100000. Smaller hides a per-operation allocation in the start-up constant;
# 10^5 puts the workload's own allocations at the same order as the constant and runs in about 8 s
# per process under callgrind. 10^6 works and takes about ten times as long -- the counts are
# exact at any `n`, so the only reason for a bigger one is to see whether a residual is per
# operation or fixed, and a difference between two `n` answers that already.
#
# Reproducibility: every process runs under `env -i` with a minimal environment, because the
# loader and libc read the environment, and with `MIMALLOC_PURGE_DELAY=-1`, because mimalloc's
# deferred purge otherwise returns pages on a wall-clock timer and the number of `mi_malloc` calls
# then depends on how fast the machine is -- found in a CI experiment, where `grow` moved between
# runs of the same binary.
#
# What is left over after those two is **one call per process**, and it is worth knowing about: the
# single-variant mode runs the variant twice by default and compares the counts digit for digit,
# and over four runs of `churn-gen` at n = 100000 three gave `small=1421435` and one gave
# `1421434`, with `dec_cold` and `mi_free` moving by the same 1. The whole of it is one call to
# `lean::mpz_to_nat_core` -- the bench turns its elapsed nanoseconds into a `Nat` to print them,
# and whether that GMP integer needs a box depends on the duration, so it is the clock entering
# the count and not the workload. So `repeat=DIFFERS(... 1421435 vs 1421434)` is the expected
# output, not a problem; read any single cell as +/-1 per process, which is up to +/-4 in a
# `--phases --minus` cell, since each of those is a difference of four processes. Load on the
# machine does not affect anything else.
#
# Timing, measured on 16 cores at the default `--jobs 6`, with another agent's valgrind running
# beside it: the 4-contestant x 9-phase table below is 45 callgrind processes and took 87 s wall
# clock (386 s CPU); a single variant at n = 100000 takes 10 s wall for its two processes, and a
# `--diff` 10 s for its two.
#
# Exit codes: 0 fine, 1 a `--expect` budget was exceeded, 2 anything else (no valgrind, no
# `bench`, a process that timed out, failed or printed no checksum).
#
# Usage:
#   scripts/alloc-count.sh <variant> [n]                 # one variant, run twice
#   scripts/alloc-count.sh --phases "<variant> ..." [n] [--minus <variant>]
#   scripts/alloc-count.sh --diff <A> <B> [n]
#   Options: --csv  --once  --twice  --keep <dir>  --jobs <k>  --timeout <s>
#            --metric small|large|grow|free_obj|dec_cold|mi_free  --expect <k> --tolerance <k>
#
# Examples:
#   # What does one churn contestant allocate, in total?
#   scripts/alloc-count.sh churn-gen 100000
#
#   # The table in the header of `Bench/Churn.lean`: each contestant's allocations per phase, over
#   # the driver's. 45 processes, about 90 s.
#   scripts/alloc-count.sh --phases "churn-gen churn-hashmap churn-arena churn-tomb" \
#     --minus churn-null 100000
#
#   # Pushing an edge onto an **empty** owned list, against the same push into a plain store:
#   # measured `small=1` for the whole run, so pushing onto the head of an empty owned list costs
#   # nothing per node. The tolerance is for the one call above, not for slack.
#   scripts/alloc-count.sh --diff b-own-gen-1e b-gen-1e 100000 --expect 1 --tolerance 50
#
#   # The same two with both of a node's edges pushed: measured `small=100001` at n = 100000, one
#   # more per node than the plain store. The plain store's own loop also allocates once per node
#   # when it pushes twice (`--diff b-gen b-gen-0e` measures 100002, `--diff b-gen-1e b-gen-0e`
#   # measures 1), so the owning store's is two per node and neither is zero.
#   scripts/alloc-count.sh --diff b-own-gen b-gen 100000 --expect 100001 --tolerance 50
#
#   # A budget that fails, to see what that looks like (exit 1):
#   scripts/alloc-count.sh --diff b-own-gen b-gen 100000 --expect 0 --tolerance 50
set -uo pipefail

REPO=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
BENCH=$REPO/.lake/build/bin/bench

N=
MODE=single
VARIANTS=
MINUS=
DIFF_A=
DIFF_B=
CSV=0
RUNS=
KEEP=
JOBS=6
TIMEOUT=600
METRIC=small
EXPECT=
TOLERANCE=0
PHASE_KEYS="fill read delete stale refill mixed scan drop"

die() { echo "alloc-count: $*" >&2; exit 2; }

positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --phases)    MODE=phases; VARIANTS=${2:?--phases needs a variant list}; shift 2 ;;
    --minus)     MINUS=${2:?--minus needs a variant}; shift 2 ;;
    --diff)      MODE=diff; DIFF_A=${2:?--diff needs two variants}; DIFF_B=${3:?--diff needs two variants}; shift 3 ;;
    --csv)       CSV=1; shift ;;
    --once)      RUNS=1; shift ;;
    --twice)     RUNS=2; shift ;;
    --keep)      KEEP=${2:?--keep needs a directory}; shift 2 ;;
    --jobs)      JOBS=${2:?--jobs needs a number}; shift 2 ;;
    --timeout)   TIMEOUT=${2:?--timeout needs seconds}; shift 2 ;;
    --metric)    METRIC=${2:?--metric needs a name}; shift 2 ;;
    --expect)    EXPECT=${2:?--expect needs a number}; shift 2 ;;
    --tolerance) TOLERANCE=${2:?--tolerance needs a number}; shift 2 ;;
    -h|--help)   sed -n '/^# Usage:/,/^set -uo/p' "${BASH_SOURCE[0]}" | sed '$d;s/^# \{0,1\}//'; exit 0 ;;
    -*)          die "unknown option $1" ;;
    *)           positional+=("$1"); shift ;;
  esac
done

case $MODE in
  single) [ ${#positional[@]} -ge 1 ] || die "usage: alloc-count.sh <variant> [n]"
          VARIANTS=${positional[0]}; N=${positional[1]:-100000}
          RUNS=${RUNS:-2} ;;
  phases) N=${positional[0]:-100000}; RUNS=${RUNS:-1}
          [ -z "$EXPECT" ] || die "--expect checks one number; use it with a variant or with --diff, not with --phases" ;;
  diff)   N=${positional[0]:-100000}; RUNS=${RUNS:-1} ;;
esac

case $METRIC in
  small|large|grow|free_obj|dec_cold|mi_free) ;;
  *) die "unknown --metric $METRIC" ;;
esac

command -v valgrind >/dev/null 2>&1 || die "valgrind is not installed; it is what does the counting. Install it (e.g. zypper in valgrind) and run again."
[ -x "$BENCH" ] || die "no benchmark binary at $BENCH -- run lake build first"
[ "$N" -ge 1 ] 2>/dev/null || die "n must be a positive integer, got '$N'"
if [ "$N" -gt 1000000 ]; then
  echo "alloc-count: n=$N; a process takes roughly $((N / 12500)) s under callgrind. Counts are" >&2
  echo "             exact at any n -- 100000 is the size the numbers in docs/ were taken at." >&2
fi

if [ -n "$KEEP" ]; then
  mkdir -p "$KEEP" || die "cannot create $KEEP"
  CGDIR=$KEEP
else
  CGDIR=$(mktemp -d) || die "mktemp failed"
  trap 'rm -rf "$CGDIR"' EXIT
fi

# One callgrind process. $1 is the output stem, $2 the variant.
run_cg() {
  local stem=$CGDIR/$1 variant=$2 rc
  timeout -k 10 "$TIMEOUT" \
    env -i PATH=/usr/bin:/bin LC_ALL=C MIMALLOC_PURGE_DELAY=-1 \
    valgrind --tool=callgrind --callgrind-out-file="$stem.cg" \
      "$BENCH" "$variant" "$N" 1 >"$stem.out" 2>"$stem.err"
  rc=$?
  if [ $rc = 124 ] || [ $rc = 137 ]; then
    echo "$variant: timed out after ${TIMEOUT}s. A lost in-place update can make a workload" > "$stem.fail"
    echo "  quadratic, which never finishes under callgrind; try a smaller n first." >> "$stem.fail"
    return
  fi
  if [ $rc != 0 ]; then
    { echo "$variant: bench exited $rc"
      grep -v '^==' "$stem.err" "$stem.out" 2>/dev/null | tail -3; } > "$stem.fail"
    return
  fi
  grep -q 'checksum' "$stem.out" || { echo "$variant: no checksum line in the bench output -- is '$variant' a variant? See the header of Bench/Bench.lean." > "$stem.fail"; return; }
  [ -s "$stem.cg" ] || { echo "$variant: callgrind wrote no output to $stem.cg" > "$stem.fail"; return; }
}

# Run a list of "stem variant" pairs, at most $JOBS at a time. The list comes in as an argument
# and not on a pipe, so that this runs in the shell itself and `die` below ends the script.
run_all() {
  local line
  while read -r line; do
    [ -n "$line" ] || continue
    while [ "$(jobs -rp | wc -l)" -ge "$JOBS" ]; do wait -n; done
    # shellcheck disable=SC2086
    run_cg $line &
  done <<< "$1"
  wait
  if compgen -G "$CGDIR/*.fail" >/dev/null; then
    cat "$CGDIR"/*.fail >&2
    die "at least one process failed; nothing was counted"
  fi
}

# `small=... large=... grow=... free_obj=... dec_cold=... mi_free=...` for one callgrind file.
parse_counts() {
  python3 -I - "$1" <<'PY'
import re, sys

# cfn= names as they appear in this binary's callgrind output.
TARGETS = {"lean_alloc_small_object_core": "small", "lean_alloc_object": "large",
           "lean_free_object": "free_obj", "lean_dec_ref_cold": "dec_cold", "mi_free": "mi_free"}
FNDEF = re.compile(r'^(c?fn)=\((\d+)\)(?:\s+(.*))?$')

names, tot = {}, dict.fromkeys(TARGETS.values(), 0)
mi_total = mi_from_large = 0
cur = pending = None
with open(sys.argv[1], errors="replace") as f:
    for line in f:
        m = FNDEF.match(line.rstrip("\n"))
        if m:
            kind, ident, nm = m.group(1), m.group(2), m.group(3)
            if nm:
                names[ident] = nm
            nm = names.get(ident, "")
            if kind == "fn":
                cur, pending = nm, None
            else:
                pending = nm
            continue
        if line.startswith("calls="):
            # `calls=` is the number of times the pending cfn= was entered from the current fn=.
            c = int(line.split("=", 1)[1].split()[0])
            if pending in TARGETS:
                tot[TARGETS[pending]] += c
            elif pending == "mi_malloc":
                mi_total += c
                if cur == "lean_alloc_object":
                    mi_from_large += c
            pending = None
# Every `lean_alloc_object` reaches `mi_malloc`; what is left is array and string growth.
tot["grow"] = mi_total - mi_from_large
print(" ".join(f"{k}={v}" for k, v in sorted(tot.items())))
PY
}

declare -A C          # C[stem,metric]
declare -A CK         # CK[stem] = checksum
METRICS="small large grow free_obj dec_cold mi_free"

collect() {
  local stem=$1 kv k v
  for kv in $(parse_counts "$CGDIR/$stem.cg"); do
    k=${kv%%=*}; v=${kv#*=}
    C[$stem,$k]=$v
  done
  CK[$stem]=$(sed -n 's/.*checksum \([0-9]*\).*/\1/p' "$CGDIR/$stem.out" | head -1)
}

commas() { printf '%s' "$1" | sed -e ':a' -e 's/\(.*[0-9]\)\([0-9]\{3\}\)/\1,\2/;ta'; }

# Compare one number against --expect / --tolerance. $1 label, $2 value.
budget() {
  local label=$1 value=$2 d
  [ -n "$EXPECT" ] || return 0
  d=$(( value - EXPECT )); [ "$d" -ge 0 ] || d=$(( -d ))
  if [ "$d" -le "$TOLERANCE" ]; then
    echo "budget OK: $label $METRIC = $value, expected $EXPECT +/- $TOLERANCE (off by $d)"
    return 0
  fi
  echo "BUDGET EXCEEDED: $label $METRIC = $value, expected $EXPECT +/- $TOLERANCE (off by $d)" >&2
  exit 1
}

case $MODE in

single)
  jobs_list="r1 $VARIANTS"
  [ "$RUNS" = 2 ] && jobs_list+=$'\n'"r2 $VARIANTS"
  run_all "$jobs_list"
  collect r1
  repeat=not-checked
  if [ "$RUNS" = 2 ]; then
    collect r2
    repeat=identical
    for m in $METRICS; do
      [ "${C[r1,$m]}" = "${C[r2,$m]}" ] || repeat="DIFFERS($m ${C[r1,$m]} vs ${C[r2,$m]})"
    done
  fi
  if [ "$CSV" = 1 ]; then
    echo "variant,n,small,large,grow,free_obj,dec_cold,mi_free,checksum,repeat"
    echo "$VARIANTS,$N,${C[r1,small]},${C[r1,large]},${C[r1,grow]},${C[r1,free_obj]},${C[r1,dec_cold]},${C[r1,mi_free]},${CK[r1]},$repeat"
  else
    echo "$VARIANTS n=$N: $(commas "${C[r1,small]}") small-object allocations, $(commas "${C[r1,large]}") large objects, $(commas "${C[r1,grow]}") grown blocks; $(commas "${C[r1,free_obj]}") small frees, $(commas "${C[r1,dec_cold]}") cold decs, $(commas "${C[r1,mi_free]}") blocks freed; runs=$RUNS repeat=$repeat"
    echo "variant=$VARIANTS n=$N small=${C[r1,small]} large=${C[r1,large]} grow=${C[r1,grow]} free_obj=${C[r1,free_obj]} dec_cold=${C[r1,dec_cold]} mi_free=${C[r1,mi_free]} checksum=${CK[r1]} repeat=$repeat"
  fi
  budget "$VARIANTS" "${C[r1,$METRIC]}"
  ;;

diff)
  jobs_list="a $DIFF_A"$'\n'"b $DIFF_B"
  [ "$RUNS" = 2 ] && jobs_list+=$'\n'"a2 $DIFF_A"$'\n'"b2 $DIFF_B"
  run_all "$jobs_list"
  collect a; collect b
  repeat=not-checked
  if [ "$RUNS" = 2 ]; then
    collect a2; collect b2
    repeat=identical
    for m in $METRICS; do
      { [ "${C[a,$m]}" = "${C[a2,$m]}" ] && [ "${C[b,$m]}" = "${C[b2,$m]}" ]; } || repeat="DIFFERS($m)"
    done
  fi
  if [ "$CSV" = 1 ]; then
    echo "metric,a,b,diff,per_n"
    for m in $METRICS; do
      d=$(( ${C[a,$m]} - ${C[b,$m]} ))
      echo "$m,${C[a,$m]},${C[b,$m]},$d,$(python3 -I -c "print(f'{$d/$N:.6f}')")"
    done
  else
    echo "diff: $DIFF_A minus $DIFF_B, n=$N (repeat=$repeat)"
    printf '  %-9s %12s %12s %12s %12s\n' metric "$DIFF_A" "$DIFF_B" diff per-n
    for m in $METRICS; do
      d=$(( ${C[a,$m]} - ${C[b,$m]} ))
      printf '  %-9s %12s %12s %12s %12s\n' "$m" "${C[a,$m]}" "${C[b,$m]}" "$d" \
        "$(python3 -I -c "print(f'{$d/$N:.6f}')")"
    done
    d=$(( ${C[a,small]} - ${C[b,small]} ))
    echo "diff=$DIFF_A-$DIFF_B n=$N small=$d large=$(( ${C[a,large]} - ${C[b,large]} )) grow=$(( ${C[a,grow]} - ${C[b,grow]} )) free_obj=$(( ${C[a,free_obj]} - ${C[b,free_obj]} )) dec_cold=$(( ${C[a,dec_cold]} - ${C[b,dec_cold]} )) mi_free=$(( ${C[a,mi_free]} - ${C[b,mi_free]} ))"
  fi
  budget "$DIFF_A-$DIFF_B" "$(( ${C[a,$METRIC]} - ${C[b,$METRIC]} ))"
  ;;

phases)
  all="$VARIANTS"
  [ -n "$MINUS" ] && all="$VARIANTS $MINUS"
  jobs_list=
  for v in $all; do
    for k in 1 2 3 4 5 6 7 8 9; do
      # The ninth boundary is the whole variant and not `-p9`, so that the `drop` row counts the
      # frees of a run that ends the way a user's does.
      if [ "$k" = 9 ]; then jv=$v; else jv=$v-p$k; fi
      jobs_list+="${v}_p${k} $jv"$'\n'
    done
  done
  run_all "$jobs_list"
  for v in $all; do for k in 1 2 3 4 5 6 7 8 9; do collect "${v}_p${k}"; done; done

  # Phase k's own allocations are chain k minus chain k-1; `prep` (p1) has no predecessor, so it
  # is reported as an absolute count and is not in the table.
  for v in $all; do
    i=1
    for ph in $PHASE_KEYS; do
      i=$(( i + 1 ))
      for m in $METRICS; do
        C[$v:$ph,$m]=$(( ${C[${v}_p${i},$m]} - ${C[${v}_p$(( i - 1 )),$m]} ))
      done
    done
  done

  print_table() {   # $1 metric
    local m=$1 v ph val
    printf '  %-8s' phase
    for v in $VARIANTS; do printf ' %11s' "${v#churn-}"; done
    echo
    for ph in $PHASE_KEYS; do
      printf '  %-8s' "$ph"
      for v in $VARIANTS; do
        val=${C[$v:$ph,$m]}
        [ -n "$MINUS" ] && val=$(( val - ${C[$MINUS:$ph,$m]} ))
        printf ' %11s' "$val"
      done
      echo
    done
  }

  if [ "$CSV" = 1 ]; then
    echo "metric,variant,phase,calls,over_minus"
    for m in $METRICS; do
      for v in $VARIANTS; do
        for ph in $PHASE_KEYS; do
          val=${C[$v:$ph,$m]}
          if [ -n "$MINUS" ]; then echo "$m,$v,$ph,$val,$(( val - ${C[$MINUS:$ph,$m]} ))"
          else echo "$m,$v,$ph,$val,"; fi
        done
      done
    done
  else
    echo "phases: $VARIANTS${MINUS:+  minus $MINUS}  n=$N"
    over=; [ -n "$MINUS" ] && over=", over the one of $MINUS"
    echo "calls to lean_alloc_small_object_core, phase k = chain(-p k) - chain(-p k-1)$over:"
    print_table small
    echo "grown blocks (mi_malloc outside lean_alloc_object), same differences:"
    print_table grow
    printf 'prep, absolute (not a difference; includes the runtime start-up):'
    for v in $all; do printf ' %s=%s' "${v#churn-}" "${C[${v}_p1,small]}"; done
    echo
    for v in $all; do
      echo "checksums $v: p1=${CK[${v}_p1]} ... p9=${CK[${v}_p9]}"
    done
  fi
  ;;
esac
