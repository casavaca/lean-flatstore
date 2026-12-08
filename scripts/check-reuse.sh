#!/usr/bin/env bash
# A write to a store reuses the table's cell instead of allocating a new one. That it does depends
# on where the compiler puts the `reset` of the table (see `clearTab` in
# FlatStore/MemPrim/Store.lean), which no test can observe and no proof constrains: if a later Lean
# version places it differently, every store operation allocates a table and frees the old one
# again, correctly and about 12% slower.
#
# This script is what notices. It counts the instructions of the ring benchmark and fails if they
# go above a ceiling chosen to sit between the two behaviours:
#
#   reuse works (measured)          3.272e9
#   CEILING                         3.48e9
#   reuse does not work (scaled)    3.70e9
#
# The broken number is the working one scaled by the 1.132 the two measured numbers stood at when
# they were both measured (3.407e9 and 3.856e9): losing the reuse costs about 12% of whatever the
# working number is, since it is an allocation and a free per store operation.
#
# The ceiling sits 6.4% above the working number and 6.2% below the broken one, so no drift small
# enough to fit under the ceiling can be the reuse failing. That margin is what absorbs ordinary
# layout work - the working number was 3.389e9 before the field offsets moved, 3.407e9 after, and
# 3.272e9 once taking a never-used slot stopped reading its header.
#
# Run it after `lake build`. A failure means the reuse stopped firing, not that anything is wrong
# with the proofs. Raise the ceiling only together with a measurement that explains the new number.
set -u

CEILING=3480000000
BENCH=.lake/build/bin/bench
N=1000000

[ -x "$BENCH" ] || { echo "build first: lake build"; exit 2; }

if perf stat -e instructions:u true >/dev/null 2>&1; then
  ir=$(perf stat -x, -e instructions:u "$BENCH" gen "$N" 1 2>&1 >/dev/null |
       grep instructions | cut -d, -f1)
elif command -v valgrind >/dev/null 2>&1; then
  out=$(mktemp)
  valgrind --tool=callgrind --callgrind-out-file="$out" "$BENCH" gen "$N" 1 >/dev/null 2>&1
  ir=$(grep '^summary:' "$out" | awk '{print $2}')
  rm -f "$out"
  echo "note: counted with callgrind, which counts the whole process and reads a little high"
else
  echo "neither perf nor valgrind is available; cannot check"; exit 2
fi

echo "gen n=$N: $ir instructions (ceiling $CEILING)"
[ "$ir" -le "$CEILING" ] || {
  echo "FAIL: above the ceiling. The table's cell is most likely being allocated per operation"
  echo "      again. Look for lean_is_exclusive around the Table constructor in"
  echo "      .lake/build/ir/Bench/Workload.c, and at clearTab in FlatStore/MemPrim/Store.lean."
  exit 1
}
echo "OK"
