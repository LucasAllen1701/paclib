#!/usr/bin/env bash
# C1: lemma-suggester test (see docs/C1.md, SPEC §8 C1). Reproduces the flagging, the sample and
# the checks; the suggestions themselves were made by hand (Claude Code) under the protocol, and
# are recorded in data/c1/MODULE.json and scripts/c1/edits/MODULE.patch.
# Needs the M1d extraction and census (scripts/m1d.sh) and the Mathlib build cache.
set -euo pipefail
cd "$(dirname "$0")/.."
# 1. flag groups of repeated proof structure in every corpus (M4a families + M1c sequences)
for c in analysis archive compfiles euclid-euler; do
  python3 scripts/c1/flag.py --data "data/m1d/$c" --corpus "scripts/m1d/$c.txt" --out "data/c1/flags-$c.json"
done
# 2. the sample rule; must reproduce the committed scripts/c1/files.txt
python3 scripts/c1/sample.py data/c1 | diff - scripts/c1/files.txt
# 3. the gate: every patched file compiles with its statements unchanged
scripts/c1/check.sh
# 4. the tally and the decision bar
python3 scripts/c1/report.py
