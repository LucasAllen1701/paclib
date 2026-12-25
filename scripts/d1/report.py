#!/usr/bin/env python3
"""D1: sort the groups that Search.lean found, and list the pairs that share two or more parts.

Usage: python3 scripts/d1/report.py <groups.jsonl> [--list named|linked|open|ctor] [--pairs]

A `@[to_additive]` pair counts as one definition, and definitions of core Lean, Std and Batteries
are left out. Each remaining group is put in the first class that fits:

  ctor    every member is a constructor of an inductive type
  named   one member is a whole definition, so Mathlib already has a name for the shared part
  linked  Mathlib already goes from one member to another, for all of them (a parent, an instance,
          or any declaration that takes one and returns the other)
  open    none of these
"""
import collections, itertools, json, sys


def load(path):
    groups = [json.loads(line) for line in open(path)]
    twin = {m['additive']: m['decl'] for g in groups for m in g['members'] if m['additive']}
    kept = []
    for g in groups:
        ms = [m for m in g['members'] if m['module'].startswith('Mathlib.')
              and m['decl'] not in twin]
        if len({m['decl'] for m in ms}) > 1:
            kept.append({**g, 'members': ms, 'links': [tuple(l) for l in g['links']]})
    return kept, len(groups)


def connected(names, links):
    names = set(names)
    seen, todo = set(), [min(names)]
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo += [b if a == x else a for a, b in links if x in (a, b)]
    return names <= seen


def cls(g):
    if all(m['kind'] == 'ctor' for m in g['members']):
        return 'ctor'
    if any(m['kind'] == 'def' for m in g['members']):
        return 'named'
    return 'linked' if connected([m['decl'] for m in g['members']], g['links']) else 'open'


def main():
    groups, total = load(sys.argv[1])
    by = collections.defaultdict(list)
    for g in groups:
        by[cls(g)].append(g)
    print(f'{total} groups, {len(groups)} without to_additive pairs and core Lean')
    for c in ['ctor', 'named', 'linked', 'open']:
        print(f'  {c:7}{len(by[c]):5}')
    if '--list' in sys.argv:
        for g in sorted(by[sys.argv[sys.argv.index('--list') + 1]], key=lambda g: -g['size']):
            print('\n' + ' '.join(g['key'].split()))
            for m in g['members']:
                print('   ', m['kind'], m['decl'], m['sub'])
    if '--pairs' in sys.argv:
        shared, linked = collections.defaultdict(set), set()
        for g in groups:
            if cls(g) == 'ctor':
                continue
            linked |= {frozenset(l) for l in g['links']}
            names = {}
            for m in g['members']:
                names.setdefault(m['decl'], m['sub'] or m['kind'])
            for a, b in itertools.combinations(sorted(names), 2):
                shared[a, b].add((names[a], names[b]))
        rows = sorted((-len(v), k, v) for k, v in shared.items() if len(v) > 1)
        print(f'{len(rows)} pairs share two or more parts, '
              f'{sum(frozenset(k) not in linked for _, k, _ in rows)} of them not linked')
        for n, (a, b), v in rows:
            parts = ', '.join(sorted(x if x == y else f'{x}={y}' for x, y in v))
            print(f"{-n}  {'linked  ' if frozenset((a, b)) in linked else 'unlinked'}  {a} | {b} | {parts}")


main()
