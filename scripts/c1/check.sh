#!/usr/bin/env bash
# C1 gate (used by CI): fetch the corpora at their pinned commits (never committed), build the
# corpus modules the sample files import, then apply each committed patch (scripts/c1/edits) to
# the pinned source and check it (scripts/c1/work.py check): the file elaborates without errors,
# every original theorem keeps its exact elaborated statement and gains no sorry, nothing outside
# the changed proofs and new lemmas changes, and every changed proof uses its group's lemma.
# Needs the Mathlib build cache (`lake exe cache get`).
set -euo pipefail
cd "$(dirname "$0")/../.."
scripts/m1d/fetch.sh
lake build paclib
for c in analysis archive compfiles euclid-euler; do
  mods=$(awk -v c="$c" '$1 == c { print $2 }' scripts/c1/files.txt)
  LEAN_ARGS=$(cat "scripts/m1d/$c.opts" 2>/dev/null || true) python3 scripts/m1d/build.py --deps-only $mods
done
python3 scripts/c1/work.py check scripts/c1/edits/*.patch
