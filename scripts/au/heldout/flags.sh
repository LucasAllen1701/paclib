#!/usr/bin/env bash
# A1 held-out set, step 1: the C1 flags on every corpus file, from the parts of M1d the flagger
# needs only (extraction, the sorry filter, the M4a Stage A census), then the C1 flagger.
# M1c compression and M4a Stage B are not rerun. The extraction skips modules whose log already
# reports a clean run, so the script can be restarted. Usage: scripts/au/heldout/flags.sh
set -euo pipefail
cd "$(dirname "$0")/../../.."
export JOBS=${JOBS:-3}
lake build paclib
scripts/m1d/fetch.sh
python3 scripts/m1d/build.py --jobs "$JOBS" @scripts/m1d/analysis.txt
lake build Archive.Examples.IfNormalization.Statement Archive.Kuratowski Archive.MiuLanguage.Basic \
  Archive.MiuLanguage.DecisionNec
lake build ProblemExtraction Compfiles.Usa1981P5
for NAME in analysis archive compfiles euclid-euler; do
  LEAN_ARGS=$(cat "scripts/m1d/$NAME.opts" 2>/dev/null || true); export LEAN_ARGS
  LIST=scripts/m1d/$NAME.txt; D=data/m1d/$NAME
  mkdir -p "$D/raw"
  xargs -P"$JOBS" -I{} sh -c 'grep -qs " 0 elaboration errors" "$1/raw/$2.log" ||
    lake env .lake/build/bin/paclib tactics --out "$1/raw" $LEAN_ARGS "$2" > "$1/raw/$2.log" 2>&1 ||
    { echo "FAILED $2"; tail -5 "$1/raw/$2.log"; }' _ "$D" {} < "$LIST"
  python3 scripts/m1d/filter.py "$LIST" "$D/raw" "$D" > "$D/filter.log"
  python3 scripts/m4a/census.py --data "$D" --corpus "$LIST" --out "$D/census.json" > "$D/census.log"
  python3 scripts/c1/flag.py --data "$D" --corpus "$LIST" --out "data/c1/flags-$NAME.json"
  echo "done $NAME"
done
# the C1 sample rule must still reproduce the committed sample
python3 scripts/c1/sample.py data/c1 | diff - scripts/c1/files.txt && echo "C1 sample reproduced"
