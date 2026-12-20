#!/usr/bin/env bash
# E1 §28: the new H-form procedure (PACLIB_HF_V2) on every module of a batch, in .lake/e1/src.
# For each module: score, list the theorems failing the new check, run hform.py on them, score again.
# Usage: scripts/e1/hform_v2_batch.sh BATCH TAG   (scores go to /tmp/v2-TAG-{before,after}.txt)
set -u
B=$1; TAG=$2
export PACLIB_HF_V2=1 PACLIB_HF_MEM_KB=${PACLIB_HF_MEM_KB:-11000000}
: > /tmp/v2-$TAG-before.txt; : > /tmp/v2-$TAG-after.txt
for M in $(cat scripts/e1/batches/$B.txt); do
  python3 scripts/e1/score.py .lake/e1/src $M /tmp/v2-$TAG-$M-before.json >> /tmp/v2-$TAG-before.txt
  python3 - "$M" "$TAG" <<'PY'
import json, sys
m, tag = sys.argv[1], sys.argv[2]
hl = json.load(open(f"/tmp/v2-{tag}-{m}-before.json"))
import os
skip = set(os.environ.get("PACLIB_HF_SKIP", "").split())  # theorems that hang the metaprogram
open(f"data/e1/hform/{m}.only", "w").write("".join(h["theorem"] + "\n" for h in hl
    if not h["hform"] and h["theorem"] not in skip))
PY
  if [ -s data/e1/hform/$M.only ]; then
    timeout 7200 python3 scripts/e1/hform.py $M 2>/tmp/v2-$TAG-$M.err | tail -1
    cp data/e1/hform/$M.json /tmp/v2-$TAG-$M-log.json
  fi
  python3 scripts/e1/score.py .lake/e1/src $M /tmp/v2-$TAG-$M-after.json >> /tmp/v2-$TAG-after.txt
  tail -1 /tmp/v2-$TAG-after.txt
done
