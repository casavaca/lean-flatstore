#!/usr/bin/env bash
# Replace Bench/baseline-ir.json with the counts a CI run measured, after showing what changes.
#
#   scripts/ci/update_baseline.sh <run id>     # the id is in the run's URL: .../actions/runs/<id>
#
# The counts have to come from CI and not from this machine: they are Cachegrind's, in the runner
# image's glibc and Valgrind, and a count taken anywhere else is a different number. Commit the
# result in the pull request that changes the counts, with a sentence in the message saying why.
# Needs the GitHub CLI (`gh`), logged in.
set -euo pipefail

RUN=${1:?usage: $0 <run id>}
BASE=Bench/baseline-ir.json
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

timeout 120 gh run download "$RUN" --name bench-ir --dir "$tmp"
[ -f "$tmp/bench-ir.json" ] || { echo "the run has no bench-ir.json" >&2; exit 2; }

python3 scripts/ci/compare_ir.py --baseline "$BASE" --current "$tmp/bench-ir.json" --no-fail \
  | sed -n '/^| variant | n |/,/^$/p'
cp "$tmp/bench-ir.json" "$BASE"
echo "wrote $BASE; review with: git diff $BASE"
