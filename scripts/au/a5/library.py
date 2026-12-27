#!/usr/bin/env python3
"""Where each of the 341 kept statements of docs/A5-lemmas.md went (docs/A5-library.md).

Reads `library.txt`, one line per statement: NUMBER|KIND NAME|TACTICS. NUMBER is the place in the list of kept statements.
KIND is P (a lemma that the A5 batch added to paclib), D (a lemma paclib already had), M (a theorem of Mathlib) or X (left out).
TACTICS prove the statement from that lemma, after `intros`. The statements are in `recheck.json`, the output of
`scripts/exact/check.py` on them in paclib's Mathlib.

Writes
* `CaseStudies/A5/Repeats.lean`: every statement that is not left out, proved from its lemma. `lake build CaseStudies` checks it.
* the tables of docs/A5-library.md, below the line `<!-- tables -->`.

Usage, from the root of paclib: python3 scripts/au/a5/library.py
"""
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DOC = ROOT / 'docs/A5-library.md'
MARK = '<!-- tables -->\n'


def main():
    stmts = [v['statement'] for v in json.load(open(HERE / 'recheck.json')).values()]
    counts = [tuple(map(int, m)) for m in re.findall(
        r'(?m)^\| (\d+) \| (\d+) \| [a-z\-, ]+ \| `', (ROOT / 'docs/A5-lemmas.md').read_text().split('\n## Removed')[0])]
    assert len(stmts) == len(counts) == 341
    groups = {}
    for line in (HERE / 'library.txt').read_text().splitlines():
        n, target, tactics = line.split('|', 2)
        kind, name = target.split(' ', 1)
        groups.setdefault((kind, name), []).append((int(n), tactics))
    where = {}
    for f in sorted((ROOT / 'Paclib').rglob('*.lean')):
        for name in re.findall(r'(?m)^theorem (\S+)', f.read_text()):
            where.setdefault(name, 'Paclib.' + '.'.join(f.relative_to(ROOT / 'Paclib').with_suffix('').parts))
    ours = {k: v for k, v in groups.items() if k[0] in 'PD'}
    mods = sorted({where[name] for _, name in ours})

    out = ['/-', 'Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.', '',
           'The statements are from https://github.com/anthropics/formal-math (commit 6bb031d) and',
           'https://github.com/openai/math (commit 25d68c0), both Apache 2.0.', '-/', 'import Mathlib'] + [f'import {m}' for m in mods] + [
           '', '/-!', '# The repeated statements of the VP ≠ VNP and ETH projects, from paclib and Mathlib', '',
           'Written by `scripts/au/a5/library.py`. Each statement of `docs/A5-lemmas.md` that `exact?` did not prove follows from the lemma',
           'named above it. The number is its place in that list.', '-/', '',
           'set_option linter.all false', 'set_option linter.unusedTactic false', 'set_option linter.unreachableTactic false', '',
           'universe ' + ' '.join(f'u_{i}' for i in range(1, 13)), '', 'namespace Paclib', '']
    for (kind, name), items in sorted(groups.items(), key=lambda g: ('PDMX'.index(g[0][0]), g[0][1])):
        if kind == 'X':
            continue
        out += [f'/-! ### `{name}`' + (' (Mathlib)' if kind == 'M' else '') + ' -/', '']
        for n, tactics in items:
            out += [f'-- {n}', f'example : {stmts[n - 1]} := by', '  intros', f'  {tactics}', '']
    out += ['end Paclib', '']
    path = ROOT / 'CaseStudies/A5/Repeats.lean'
    path.parent.mkdir(exist_ok=True)
    path.write_text('\n'.join(out))

    def code(s):
        return '`' + s.replace('|', '\\|') + '`'

    def rows(kind):
        items = [(name, its) for (k, name), its in groups.items() if k == kind]
        return sorted(items, key=lambda x: (-sum(counts[n - 1][0] for n, _ in x[1]), x[0]))

    t = []
    for kind, title in (('P', 'New in paclib'), ('D', 'Already in paclib')):
        t += [f'## {title}', '', '| Lemma | Module | Statements | Occurrences |', '|---|---|---|---|']
        t += [f'| `{name}` | `{where[name]}` | {", ".join(str(n) for n, _ in its)} | {sum(counts[n - 1][0] for n, _ in its)} |'
              for name, its in rows(kind)]
        t.append('')
    t += ['## Cases of a Mathlib theorem', '', '| Theorem | Statements | Occurrences | The first of them |', '|---|---|---|---|']
    t += [f'| `{name}` | {", ".join(str(n) for n, _ in its)} | {sum(counts[n - 1][0] for n, _ in its)} | {code(stmts[its[0][0] - 1])} |'
          for name, its in rows('M')]
    t += ['', '## Left out', '', '| Number | Why | Statement |', '|---|---|---|']
    why = {'constants': 'constants of one proof', 'identity': 'arithmetic with fixed numbers'}
    t += [f'| {n} | {why[name]} | {code(stmts[n - 1])} |' for n, name in sorted((n, name) for name, its in rows('X') for n, _ in its)]
    doc = DOC.read_text()
    DOC.write_text(doc[:doc.index(MARK) + len(MARK)] + '\n' + '\n'.join(t) + '\n')
    for kind in 'PDMX':
        print(kind, len(rows(kind)), 'names,', sum(len(its) for _, its in rows(kind)), 'statements')


if __name__ == '__main__':
    main()
