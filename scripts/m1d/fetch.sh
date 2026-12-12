#!/usr/bin/env bash
# M1d: fetch the third-party corpora at their pinned commits into .lake/corpora/ (never committed;
# .lake/ is ignored). Mathlib's Archive/ and Counterexamples/ come with the pinned Mathlib package.
set -euo pipefail
cd "$(dirname "$0")/../.."
fetch() {  # name url commit
  local dir=.lake/corpora/$1
  if [ ! -d "$dir/.git" ]; then
    git init -q "$dir"
    git -C "$dir" remote add origin "$2"
  fi
  if [ "$(git -C "$dir" rev-parse -q --verify HEAD 2>/dev/null)" != "$3" ]; then
    git -C "$dir" fetch -q --depth 1 origin "$3"
    git -C "$dir" checkout -q --detach FETCH_HEAD
  fi
  echo "$1: $(git -C "$dir" rev-parse HEAD)"
}
# Terence Tao, "Analysis I" Lean companion (Apache-2.0); Lean v4.36.0, Mathlib fc4f59e5
fetch analysis https://github.com/teorth/analysis.git 554b68e71ada4b4af7d48e860179a67400fc4ec7
# compfiles (Apache-2.0): the last commit pinning Lean v4.36.0 and Mathlib fc4f59e5
fetch compfiles https://github.com/dwrensha/compfiles.git 238fdcc7644e89452b772cebb3ab717bfed7e9f9
