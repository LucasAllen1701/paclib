#!/usr/bin/env python3
"""The lemmas of a corpus that its files share, and that mention only Lean and Mathlib.

usage: shared.py LINKS.jsonl --stmts DIR... [--modules 2] --keys KEYS.txt             (step 1)
       shared.py LINKS.jsonl --stmts DIR... [--modules 2] --sources DIR... --lean OUT.lean   (step 2)

LINKS.jsonl is the output of Links.lean, and DIR of `paclib stmts` on the same modules. A lemma is taken if at least
`--modules` modules other than its own use it. Step 1 writes the keys of these lemmas, for `paclib stmts --print KEYS.txt`.
With the output of that, step 2 writes the statements, one per line, for `scripts/exact/check.py` (the exact? rule).
"""
import argparse, glob, json


def groups(dirs):
    for d in dirs:
        for f in sorted(glob.glob(d + '/*.json')):
            yield from ((f, g) for g in json.load(open(f))['groups'])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('links')
    ap.add_argument('--stmts', nargs='+', required=True)
    ap.add_argument('--modules', type=int, default=2)
    ap.add_argument('--keys')
    ap.add_argument('--sources', nargs='+')
    ap.add_argument('--lean')
    a = ap.parse_args()
    decls = [json.loads(line) for line in open(a.links)]
    take = {d['name'] for d in decls if d['kind'] == 'theorem' and d['lib'] and not d['private']
            and len([m for m in d['userModules'] if m != d['module']]) >= a.modules}
    keys = {}
    for _, g in groups(a.stmts):
        for m in g['members']:
            if m['decl'] in take:
                keys.setdefault(g['key'], []).append(m['decl'])
    print(f'{len(take)} lemmas, {len(keys)} statements; no statement for',
          sorted(take - {n for ns in keys.values() for n in ns}))
    if a.keys:
        open(a.keys, 'w').write('\n'.join(keys) + '\n')
    if a.lean:
        src = {g['key']: g['source'] for _, g in groups(a.sources) if g['source']}
        print('does not print back:', [ns for k, ns in keys.items() if k not in src])
        with open(a.lean, 'w') as out:
            for k, ns in keys.items():
                if k in src:
                    out.write(f"theorem {ns[0]} : {' '.join(src[k].split())} := by\n  sorry\n\n")


if __name__ == '__main__':
    main()
