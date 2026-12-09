#!/usr/bin/env bash
# CI does not run this script. The CI gate (.github/workflows/ci.yml, scripts/ci/compare_ir.py)
# counts `gen` and seven other variants under Cachegrind against Bench/baseline-ir.json and fails
# above +1%, which also catches the reuse lost in one place only (+5.5% and +10.8% below), which
# this ceiling does not. This script stays for a local check with `perf`, whose counts are not
# Cachegrind's and are not comparable with the baseline.
#
# A write to a store reuses the table's cell instead of allocating a new one. That it does depends
# on where the compiler puts the `reset` of the table (see `clearTab` in
# FlatStore/MemPrim/Store.lean), which no test can observe and no proof constrains: if a later Lean
# version places it differently, a store operation allocates a table and frees the old one again,
# correctly and slower.
#
# `clearTab` is used in two places, a write (`Store.modifyTab`) and an allocation
# (`Store.allocW`), and either can lose the reuse. Measured on `gen` at n = 1e6, by building each
# failure:
#
#   reuse works in both             3.049e9
#   lost in an allocation only      3.216e9   (+5.5%)
#   lost in a write only            3.377e9   (+10.8%)
#   CEILING                         3.48e9
#   lost in both                    3.543e9   (+16.2%)
#
# So this script notices the reuse being lost in both places, which is what a change to the
# compiler's `ResetReuse` would do, with 1.8% to spare. It does NOT notice either place alone: both
# of those numbers are under the ceiling. After a change to `modifyTab`, `allocW` or `clearTab`,
# compare the number this prints with 3.049e9 by eye; the ceiling is for a new toolchain.
#
# The cost is per object and not a share of the run: 328 instructions per object for a write, at
# any n, on top of 178e6 instructions that do not depend on n. A percentage therefore means nothing
# without its n - the same failure in a write is 7.1% at n = 1e5 and 10.8% at n = 1e6. The "12%"
# and "+13%" this file and the docs used to give (3.407e9 against 3.856e9) were this failure, in
# both places at n = 1e6, on the code of that time.
#
# The ceiling is loose above the working number on purpose: that is what absorbs ordinary layout
# work. The working number was 3.389e9 before the field offsets moved, 3.407e9 after, 3.272e9 once
# taking a never-used slot stopped reading its header, and 3.049e9 once addresses became machine
# words.
#
# A different and much louder failure: if the slot is not cleared at all before the new table is
# built, the table stays shared, the memories inside it are copied on every field write and the
# ring is quadratic - 10.6e9 instructions at n = 1e4 and 1.04e12 at n = 1e5. That one needs no
# ceiling to notice; `lincheck` fails on it too.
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
