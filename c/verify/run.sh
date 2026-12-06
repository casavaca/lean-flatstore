#!/bin/bash
# Checks `c/mem.c` against the Lean definitions in `Bytestore/Mem.lean`.
#
#   c/verify/run.sh            runs the sanitizer test with gcc and clang, at -O0 and -O3
#   c/verify/run.sh cbmc       also runs CBMC, which covers every input; needs `cbmc` on PATH
#                              or in CBMC
set -eu
cd "$(dirname "$0")/../.."
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT

for cc in gcc clang; do
  command -v "$cc" >/dev/null || { echo "$cc: not installed, skipped"; continue; }
  for opt in -O0 -O3; do
    "$cc" $opt -std=c11 -Wall -Wextra -fsanitize=undefined,address \
      -I c/verify/stub -o "$out/santest" c/verify/santest.c
    echo "$cc $opt: $("$out/santest")"
  done
done

if [ "${1-}" = cbmc ]; then
  cbmc=${CBMC-cbmc}
  for f in verify_read64 verify_read64n verify_read64n_big verify_write64; do
    echo "cbmc $f:"
    "$cbmc" --bounds-check --pointer-check --conversion-check --unsigned-overflow-check \
      --unwind 30 -I c/verify/stub --function "$f" c/verify/harness.c | tail -2
  done
fi
