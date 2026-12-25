#!/usr/bin/env bash
# A4, step 1: the H-form inputs of the cross-file run (scripts/au/a4/files.txt), in .lake/a4/in.
# A file with a committed H-form patch (A1's held-out set, scripts/au/heldout/hform/, or this
# run's own, scripts/au/a4/hform/) is patched; any other is put in H-form by the H-formalizer
# (two passes, as A1 and A3 did) and its patch is written to scripts/au/a4/hform/.
# usage: hform.sh [MODULE…]   (default: every file of the run; JOBS files at a time)
set -uo pipefail
cd "$(dirname "$0")/../../.."
export PATH=$HOME/.elan/bin:$PATH PACLIB_HF_V2=1 PACLIB_HF_MEM_KB=${PACLIB_HF_MEM_KB:-6000000}
MODS=("$@")
[ ${#MODS[@]} -eq 0 ] && mapfile -t MODS < <(grep -v '^#' scripts/au/a4/files.txt | awk '{print $2}')
mkdir -p data/a4/logs scripts/au/a4/hform
one() {
  M=$1; rel=${M//.//}.lean
  orig=$(python3 -c "import sys; sys.path.insert(0, 'scripts/c1'); import work; print(work.orig_path('$M'))")
  mkdir -p ".lake/a4/in/$(dirname "$rel")" ".lake/e1/src/$(dirname "$rel")"
  [ -f ".lake/a4/in/$rel" ] && { echo "$M: ready"; return; }
  for P in scripts/au/a4/hform/$M.patch scripts/au/heldout/hform/$M.patch; do
    if [ -f "$P" ]; then
      mkdir -p /tmp/a4-patch/$M && cp "$orig" "/tmp/a4-patch/$M/x.lean"
      patch -s "/tmp/a4-patch/$M/x.lean" "$P" && cp "/tmp/a4-patch/$M/x.lean" ".lake/a4/in/$rel"
      echo "$M: patched from $P"; return
    fi
  done
  cp "$orig" ".lake/e1/src/$rel"
  for pass in 1 2; do python3 scripts/e1/hform.py "$M" --all >> "data/a4/logs/$M.hform.log" 2>&1; done
  cp ".lake/e1/src/$rel" ".lake/a4/in/$rel"
  diff -u --label "a/$rel" --label "b/$rel" "$orig" ".lake/a4/in/$rel" > "scripts/au/a4/hform/$M.patch"
  echo "$M: H-formalizer done"
}
export -f one
lake build paclib >/dev/null
printf '%s\n' "${MODS[@]}" | xargs -P"${JOBS:-2}" -I{} bash -c 'one {}'
echo ALLDONE
