#!/usr/bin/env python3
"""The exact? rule (SPEC §9.1): which lemmas can `exact?` prove from Mathlib alone?

Reads Lean files whose lemmas are written one statement per line, as the antiunifier writes them:

    open Foo in                                  (optional)
    /-- docstring -/
    theorem NAME : STATEMENT := by

and checks each STATEMENT with `by intros; exact?` in a file that imports `Mathlib` and nothing of
paclib, so `exact?` cannot find the lemma itself or its neighbours. Each proof that `exact?` finds
is then compiled on its own, to make sure it is a proof.

Usage:
  python3 scripts/exact/check.py [--jobs 4] [--heartbeats 1000000] [--out FILE] [--root DIR] FILE.lean...

--root DIR runs Lean in another Lake project (default: paclib), for statements written against
that project's Mathlib (A5: the outside corpora are on older Mathlib versions).

Writes JSON: {"FILE::NAME": {"statement", "open", "closed", "timeout", "proof"}}. A lemma is
`closed` when `exact?` proved it and the proof compiled; such a lemma does not go into paclib.
A `timeout` counts as not closed.
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_ROOT = ROOT
THM = re.compile(r'theorem (\S+) : (.*) := by$')


def lemmas(path):
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        m = THM.match(line)
        if not m:
            continue
        opn = ''
        for j in (i - 1, i - 2):
            if j >= 0 and lines[j].startswith('open ') and lines[j].endswith(' in'):
                opn = lines[j]
        yield m.group(1), m.group(2), opn


def run_lean(path):
    out = subprocess.run(['lake', 'env', 'lean', '--json', str(path)], cwd=LEAN_ROOT,
                         capture_output=True, text=True)
    msgs = []
    for line in out.stdout.splitlines():
        if line.startswith('{'):
            msgs.append(json.loads(line))
    return msgs


def check(items, tactic, jobs, heartbeats, tmp):
    """Runs `tactic(item)` on each item, one example per line; returns the messages per item."""
    chunks = [items[k::jobs] for k in range(jobs)]
    files = []
    for k, chunk in enumerate(chunks):
        if not chunk:
            continue
        lines = ['import Mathlib', '', f'set_option maxHeartbeats {heartbeats}', '']
        where = {}
        for key, it in chunk:
            where[len(lines) + 1] = key
            opn = it['open'] + ' ' if it['open'] else ''
            lines.append(f'{opn}example : {it["statement"]} := by intros; {tactic(it)}')
        path = pathlib.Path(tmp) / f'C{k}.lean'
        path.write_text('\n'.join(lines) + '\n')
        files.append((path, where))
    res = {}
    with ThreadPoolExecutor(jobs) as pool:
        for (path, where), msgs in zip(files, pool.map(lambda f: run_lean(f[0]), files)):
            for key in where.values():
                res[key] = []
            for m in msgs:
                key = where.get(m['pos']['line'])
                if key is not None:
                    res[key].append((m['severity'], m['data']))
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='+', type=pathlib.Path)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--heartbeats', type=int, default=1000000)
    ap.add_argument('--out', type=pathlib.Path)
    ap.add_argument('--root', type=pathlib.Path, default=ROOT)
    a = ap.parse_args()
    global LEAN_ROOT
    LEAN_ROOT = a.root.resolve()

    items = []
    for f in a.files:
        for name, stmt, opn in lemmas(f):
            items.append((f'{f}::{name}', {'statement': stmt, 'open': opn, 'closed': False,
                                           'timeout': False, 'proof': None}))
    print(f'{len(items)} lemmas', file=sys.stderr)
    with tempfile.TemporaryDirectory() as tmp:
        found = check(items, lambda it: 'exact?', a.jobs, a.heartbeats, tmp)
        for key, it in items:
            msgs = found[key]
            errs = [d for s, d in msgs if s == 'error']
            tries = [d for s, d in msgs if s == 'information' and 'Try this' in d]
            it['timeout'] = any('heartbeats' in d for d in errs)
            if tries and not errs:
                proof = tries[0].split('Try this:')[-1].strip()
                it['proof'] = proof.removeprefix('[apply]').strip()
        # Compile each proof that exact? found.
        cands = [(k, it) for k, it in items if it['proof']]
        compiled = check(cands, lambda it: it['proof'], a.jobs, a.heartbeats, tmp)
        for key, it in cands:
            it['closed'] = not any(s == 'error' for s, _ in compiled[key])
    res = dict(items)
    text = json.dumps(res, indent=1, ensure_ascii=False)
    if a.out:
        a.out.write_text(text + '\n')
    else:
        print(text)
    n = sum(it['closed'] for it in res.values())
    t = sum(it['timeout'] for it in res.values())
    print(f'closed by exact?: {n} of {len(res)}; timeouts: {t}', file=sys.stderr)


if __name__ == '__main__':
    main()
