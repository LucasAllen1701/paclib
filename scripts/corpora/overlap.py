#!/usr/bin/env python3
"""Definitions that several repositories have in common, from the files of `measure.py --defs` (docs/corpora.md).

  overlap.py [--name NAME]... NAME1=FILE1 NAME2=FILE2 ...

Prints how many definition texts each pair of repositories shares (same text up to the name), the texts that
most repositories share, and for each `--name` how many definitions in each repository have that name.
"""
import argparse, collections, pickle

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('--name', action='append', default=[])
ap.add_argument('repos', nargs='+')
args = ap.parse_args()

repos = {}
for spec in args.repos:
    repo, path = spec.split('=', 1)
    with open(path, 'rb') as f:
        repos[repo] = pickle.load(f)

print('| |' + '|'.join(repos) + '|\n|' + '---|' * (len(repos) + 1))
for a in repos:
    print(f'|{a}|' + '|'.join('' if a == b else str(len(repos[a][0].keys() & repos[b][0].keys())) for b in repos) + '|')
shared = collections.Counter(h for texts, _ in repos.values() for h in texts)
print(f'\n{sum(n > 1 for n in shared.values())} texts in two or more, {sum(n > 2 for n in shared.values())} in three or more')
for h, n in shared.most_common(20):
    print(n, next(texts[h][0] for texts, _ in repos.values() if h in texts)[:140])
for name in args.name:
    print(name, {repo: names[name] for repo, (_, names) in repos.items() if name in names})
