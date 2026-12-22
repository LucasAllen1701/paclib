#!/usr/bin/env bash
# A1 piece 4: the cross-file path end to end on two test files (scripts/au/test/A1Test/X.lean and
# Y.lean), each with one instance of `σ 1 (2 ^ (k + n)) = 2 ^ (k + n + 1) - 1`. Expect one lemma,
# in its own shared module, used by both files.
set -euo pipefail
cd "$(dirname "$0")/../.."
mkdir -p .lake/e1/src/A1Test
cp scripts/au/test/A1Test/*.lean .lake/e1/src/A1Test/
rm -rf .lake/a1/cross-in/A1Test
PACLIB_AU_SECONDS=${PACLIB_AU_SECONDS:-120} python3 scripts/au/cross.py A1Test.X A1Test.Y
rm -rf .lake/a1/cross-in/A1Test
