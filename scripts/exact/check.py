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
A `timeout` counts as not closed. An `error` means that the statement was not tested (it
did not elaborate, or its Lean process died, for instance for lack of memory); it does not count as kept either.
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
LEAN_ENV = None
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


def lake_env():
    """The environment `lake env` sets, read once: a `lake` that stays open next to each Lean process
    can hold 1 GB, in a project with a large lakefile."""
    out = subprocess.run(['lake', 'env', 'env', '-0'], cwd=LEAN_ROOT, capture_output=True, text=True, check=True)
    return dict(kv.split('=', 1) for kv in out.stdout.split('\0') if '=' in kv)


def run_lean(path):
    out = subprocess.run(['lean', '--json', str(path)], cwd=LEAN_ROOT, env=LEAN_ENV,
                         capture_output=True, text=True)
    msgs = []
    for line in out.stdout.splitlines():
        if line.startswith('{'):
            msgs.append(json.loads(line))
    return msgs


def run_batch(k, batch, tactic, heartbeats, tmp):
    """Runs `tactic(item)` on each item of a batch, one example per line, in one Lean process."""
    # An unknown name must be an error, not a new variable; printed statements use universes u_1, u_2, …
    lines = ['import Mathlib', '', 'set_option autoImplicit false',
             'universe ' + ' '.join(f'u_{i}' for i in range(1, 13)),
             'set_option maxRecDepth 100000', f'set_option maxHeartbeats {heartbeats}', '']
    where = {}
    for key, it in batch:
        opn = it['open'] + ' ' if it['open'] else ''
        lines.append(f'{opn}example : {it["statement"]} := by intros; {tactic(it)}')
        where[len(lines)] = key
    # The last line shows that Lean got to the end: a process killed on the way does not print it.
    lines.append('#eval "END OF BATCH"')
    path = pathlib.Path(tmp) / f'C{k}.lean'
    path.write_text('\n'.join(lines) + '\n')
    msgs = run_lean(path)
    finished = any('END OF BATCH' in m['data'] for m in msgs)
    res = {key: [] for key in where.values()}
    for m in msgs:
        key = where.get(m['pos']['line'])
        if key is not None:
            res[key].append((m['severity'], m['data']))
    return finished, res


def check(items, tactic, jobs, heartbeats, tmp, size=10):
    """The messages per item, or None for an item that no Lean process got through.

    Batches are small, because the memory `exact?` uses grows with the number of goals. The items of
    a batch whose process died are run again one by one, one process at a time."""
    batches = [items[i:i + size] for i in range(0, len(items), size)]
    res = {}
    again = []
    with ThreadPoolExecutor(jobs) as pool:
        runs = pool.map(lambda kb: run_batch(kb[0], kb[1], tactic, heartbeats, tmp), enumerate(batches))
        for n, (batch, (finished, r)) in enumerate(zip(batches, runs), 1):
            if finished:
                res.update(r)
            else:
                again += batch
            print(f'batch {n}/{len(batches)}{"" if finished else ": died, to run again"}',
                  file=sys.stderr, flush=True)
    for n, item in enumerate(again):
        finished, r = run_batch(f'r{n}', [item], tactic, heartbeats, tmp)
        res[item[0]] = r[item[0]] if finished else None
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='+', type=pathlib.Path)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--heartbeats', type=int, default=1000000)
    ap.add_argument('--out', type=pathlib.Path)
    ap.add_argument('--root', type=pathlib.Path, default=ROOT)
    a = ap.parse_args()
    global LEAN_ROOT, LEAN_ENV
    LEAN_ROOT = a.root.resolve()
    LEAN_ENV = lake_env()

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
            if msgs is None:
                it['error'] = 'the Lean process died'
                continue
            errs = [d for s, d in msgs if s == 'error']
            tries = [d for s, d in msgs if s == 'information' and 'Try this' in d]
            it['timeout'] = any('heartbeats' in d for d in errs)
            # an error other than exact?'s own: the statement did not elaborate, so nothing was tested
            other = [d for d in errs if 'could not close the goal' not in d and 'heartbeats' not in d]
            if other:
                it['error'] = other[0]
            if tries and not errs:
                proof = tries[0].split('Try this:')[-1].strip()
                it['proof'] = proof.removeprefix('[apply]').strip()
        # Compile each proof that exact? found.
        cands = [(k, it) for k, it in items if it['proof']]
        compiled = check(cands, lambda it: it['proof'], a.jobs, a.heartbeats, tmp)
        for key, it in cands:
            it['closed'] = compiled[key] is not None and not any(s == 'error' for s, _ in compiled[key])
    res = dict(items)
    text = json.dumps(res, indent=1, ensure_ascii=False)
    if a.out:
        a.out.write_text(text + '\n')
    else:
        print(text)
    n = sum(it['closed'] for it in res.values())
    t = sum(it['timeout'] for it in res.values())
    print(f'closed by exact?: {n} of {len(res)}; timeouts: {t}; '
          f'not tested: {sum("error" in it for it in res.values())}', file=sys.stderr)


if __name__ == '__main__':
    main()
