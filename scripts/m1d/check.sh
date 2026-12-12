#!/usr/bin/env bash
# M1d check (used by CI): fetch the corpora at their pinned commits, build the learned libraries
# and the corpus modules that the rewritten files import, then re-apply each corpus's committed
# rewrites (scripts/m1d/NAME/edits.json) and compile every rewritten file (scripts/m1c/check.py).
# Needs the Mathlib build cache (`lake exe cache get`).
set -euo pipefail
cd "$(dirname "$0")/../.."
scripts/m1d/fetch.sh
lake build LearnedCorpora
lake build ProblemExtraction Compfiles.Usa1981P5 Archive.Examples.IfNormalization.Statement \
  Archive.Kuratowski Archive.MiuLanguage.Basic Archive.MiuLanguage.DecisionNec
for c in analysis:Analysis archive:Archive compfiles:Compfiles euclid-euler:EuclidEuler; do
  name=${c%%:*}; learned=${c##*:}; edits=scripts/m1d/$name/edits.json
  [ -f "$edits" ] || continue
  mods=$(python3 -c 'import json,sys; print(" ".join(sorted({e["module"] for e in json.load(open(sys.argv[1]))})))' "$edits")
  [ -n "$mods" ] && python3 scripts/m1d/build.py --deps-only $mods
  LEAN_ARGS=$(cat "scripts/m1d/$name.opts" 2>/dev/null || true) \
    python3 scripts/m1c/check.py "$edits" ".lake/m1d-check/$name" "Paclib.Learned.M1d.$learned"
done
