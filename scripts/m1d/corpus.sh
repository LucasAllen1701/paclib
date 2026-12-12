#!/usr/bin/env bash
# M1d, one corpus: extract, drop sorried theorems, M1c (with the compile check) and its optimistic
# bound, the CI check, and the M4a Stage A census. Usage: scripts/m1d/corpus.sh NAME LEARNED
#   NAME     corpus name; its module list is scripts/m1d/NAME.txt
#   LEARNED  last component of the learned library module Paclib.Learned.M1d.LEARNED
# The corpus modules' own imports must already be built (see scripts/m1d.sh). The corpus's
# lakefile options (scripts/m1d/NAME.opts, as `-Dname=value`) apply to extraction and compiling.
set -euo pipefail
cd "$(dirname "$0")/../.."
NAME=$1; LEARNED=$2; JOBS=${JOBS:-3}
LEAN_ARGS=$(cat "scripts/m1d/$NAME.opts" 2>/dev/null || true); export LEAN_ARGS
LIST=scripts/m1d/$NAME.txt; D=data/m1d/$NAME
mkdir -p "$D/raw" scripts/m1d/"$NAME" Paclib/Learned/M1d
# 1. tactic scripts of every written theorem, with a flag for theorems that depend on `sorry`
#    (a module whose log already reports a clean extraction is skipped)
xargs -P"$JOBS" -I{} sh -c 'grep -qs " 0 elaboration errors" "$1/raw/$2.log" ||
  lake env .lake/build/bin/paclib tactics --out "$1/raw" $LEAN_ARGS "$2" > "$1/raw/$2.log" 2>&1 ||
  { echo "FAILED $2"; tail -5 "$1/raw/$2.log"; }' _ "$D" {} < "$LIST"
# 2. keep proved theorems only; corpus statistics in $D/corpus.json
python3 scripts/m1d/filter.py "$LIST" "$D/raw" "$D" | tee "$D/filter.log"
# 3. M1c: select macros, compile the library, rewrite and compile every file, revert, repeat
python3 scripts/m1c/compress.py --jobs "$JOBS" --data "$D" --corpus "$LIST" --out "$D/compress.json" \
  --learned "Paclib/Learned/M1d/$LEARNED.lean" --learned-module "Paclib.Learned.M1d.$LEARNED" \
  --edits "scripts/m1d/$NAME/edits.json" --work ".lake/m1d/$NAME" | tee "$D/compress.log"
# 4. the check CI runs
lake build "Paclib.Learned.M1d.$LEARNED"
M1C_JOBS=$JOBS python3 scripts/m1c/check.py "scripts/m1d/$NAME/edits.json" ".lake/m1d-check/$NAME" \
  "Paclib.Learned.M1d.$LEARNED" | tee "$D/check.log"
# 5. M1c optimistic bound (selection only): 3-character names, constants as parameters,
#    windows of up to 10 tactics, up to 6 parameters
python3 scripts/m1c/compress.py --dry --name-len 3 --generic --max-arity 6 --max-len 10 \
  --data "$D" --corpus "$LIST" --out "$D/bound.json" | tee "$D/bound.log"
# 6. M4a Stage A census
python3 scripts/m4a/census.py --data "$D" --corpus "$LIST" --out "$D/census.json" | tee "$D/census.log"
# 7. M4a Stage B, only if the median proof of the family members is at least 100 characters
#    (decided before the run: a one-line use costs about 30). The generalizer imports the member
#    files, so they are compiled first.
MED=$(python3 scripts/m1d/members.py "$D" "$LIST")
echo "median proof length of family members: $MED" | tee "$D/members.log"
if python3 -c "import sys; sys.exit(0 if float(sys.argv[1]) >= 100 else 1)" "$MED"; then
  python3 -c 'import json,sys; print("\n".join(sorted({m for f in json.load(open(sys.argv[1]))["families"] for m in f["modules"]})))' \
    "$D/census.json" > "$D/hosts.txt"
  python3 scripts/m1d/build.py --jobs "$JOBS" "@$D/hosts.txt"
  python3 scripts/m4a/generalize.py --jobs "$JOBS" --data "$D" --corpus "$LIST" | tee "$D/generalize.log"
  python3 scripts/m4a/apply.py --jobs "$JOBS" --data "$D" --corpus "$LIST" --no-listing \
    --edits "scripts/m1d/$NAME/m4a-edits.json" --work ".lake/m1d-m4a/$NAME" | tee "$D/apply.log"
  M4A_JOBS=$JOBS python3 scripts/m4a/check.py "scripts/m1d/$NAME/m4a-edits.json" \
    ".lake/m1d-m4a-check/$NAME" | tee "$D/m4a-check.log"
fi
