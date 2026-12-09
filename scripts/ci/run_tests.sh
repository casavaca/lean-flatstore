#!/usr/bin/env bash
# The test executables of README.md's "Running it", each under a timeout, each judged by its exit
# status. Run after `lake build`. A timeout is a failure: a lost in-place update can make a
# workload quadratic, and then a process does not end.
#
# ownfuzz returns 1 on a mismatch; its last line is checked as well, as a second guard.
set -uo pipefail

BIN=.lake/build/bin
fail=0

run() {  # run SECONDS NAME ARGS...
  local t=$1 name=$2; shift 2
  echo "::group::$name $*"
  local out rc
  out=$(timeout -k 10 "$t" "$BIN/$name" "$@" 2>&1); rc=$?
  printf '%s\n' "$out" | tail -n 40
  echo "::endgroup::"
  if [ $rc -eq 124 ] || [ $rc -eq 137 ]; then
    echo "::error title=$name::timed out after $t s"; fail=1
  elif [ $rc -ne 0 ]; then
    echo "::error title=$name::exit status $rc"; fail=1
  elif [ "$name" = ownfuzz ] && ! printf '%s\n' "$out" | grep -q '^done, 0 mismatching seeds'; then
    echo "::error title=ownfuzz::mismatching seeds"; fail=1
  fi
}

run 300 difftest   20000
run 300 owndiff    20000
run 300 ownfuzz    3000 20
run 300 shapetest  20 5000
run 300 gendiff    20 5000
run 300 owngendiff 20 3000
# Wall-clock based (ratio under 3x when n doubles, minimum of 3); on a shared VM that margin is
# what keeps it from being noise: linear is about 2x, quadratic 4x.
run 300 lincheck   100000 3
# A smoke test: it has no verdict of its own, but it must finish.
run 300 widebench  1000000

exit $fail
