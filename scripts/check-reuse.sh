#!/usr/bin/env bash
# An operation of the store allocates no object of its own: a store is one row of memories, a write
# takes a memory out of the row, writes it in place and puts it back, and an allocation hands what
# it claims on to its writes without building a tuple. No test observes this and no proof constrains
# it, so a change to the store or to the compiler can give it up, correct and slower. This counts
# the instructions of the ring benchmark, `gen`, which shows it.
#
# Measured on `gen` at n = 1e6 when the ceiling was set: 1.565e9, of which the single bounds check
# for a new object's fields (`Mem.block`) is worth 0.067e9. The ceiling is 5% above, so it notices
# an object allocated once for each object of the ring, at 100 instructions or so, and it does not
# notice the loss of `Mem.block` alone.
#
# A memory written while the array still holds it is copied, which is quadratic and much louder:
# `lincheck` fails on it for the slot map's operations. The heap's operations are on no path
# `gen` or `lincheck` takes.
#
# Run it after `lake build`. A failure means a cost appeared, not that anything is wrong with the
# proofs. Raise the ceiling only together with a measurement that explains the new number.
set -u

CEILING=1650000000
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
  echo "FAIL: above the ceiling. An operation is most likely allocating an object again. Look for"
  echo "      lean_alloc_ctor in the loops of .lake/build/ir/Bench/Workload.c, and compare"
  echo "      FlatStore/MemPrim/Store.lean with what it says about taking memories out."
  exit 1
}
echo "OK"
