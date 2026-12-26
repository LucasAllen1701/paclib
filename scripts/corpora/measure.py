#!/usr/bin/env python3
"""Size, versions and definitions of a Lean repository, read from a git clone (docs/corpora.md).

  measure.py CLONE [FOLDER] [--defs FILE]

Prints one JSON object. Nothing is built or checked out: the files are streamed from `git archive HEAD`,
so `git clone --depth 1 --no-checkout URL` is enough. Declarations are found by a regular expression at the
start of a line, after comments are removed. This is a count, not a parse: declarations that are indented or
made by a macro are missed.

`--defs FILE` also saves the definitions for `overlap.py`: a hash of each text (kind, binders, type and body,
with the name removed and white space collapsed) and the last part of each name.
"""
import argparse, collections, hashlib, json, os, pickle, re, subprocess, tarfile

MODIFIERS = r'(?:(?:private|protected|noncomputable|partial|unsafe|public|meta|scoped|local|@\[[^\]]*\])\s+)*'
DECL = re.compile(r'^' + MODIFIERS + r'(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)'
                  r'\b[ \t]*([^\s:({\[]*)', re.M)
DEFINITIONS = {'def', 'abbrev', 'structure', 'class', 'inductive'}
NEXT_TOP_LEVEL = re.compile(r'\n(?=\S)')
BLOCK_COMMENT = re.compile(r'/-.*?-/', re.S)
LINE_COMMENT = re.compile(r'--[^\n]*')
IMPORT = re.compile(r'^\s*(?:public |meta |private )*import (?:all )?(\S+)', re.M)
MIN_TEXT = 40  # shorter definitions are left out of the comparison between repositories

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('clone')
ap.add_argument('folder', nargs='?')
ap.add_argument('--defs')
args = ap.parse_args()

cmd = ['git', '-C', args.clone, 'archive', '--format=tar', 'HEAD'] + ([args.folder] if args.folder else [])
git = subprocess.Popen(cmd, stdout=subprocess.PIPE)
counts, imports, toolchains, mathlib = (collections.Counter() for _ in range(4))
licences, texts, names = [], {}, collections.Counter()

with tarfile.open(fileobj=git.stdout, mode='r|', bufsize=1 << 20) as tar:
    for member in tar:
        if not member.isfile():
            continue
        base = os.path.basename(member.name)
        read = lambda: tar.extractfile(member).read().decode('utf8', 'replace')
        if re.match(r'(LICEN[SC]E|COPYING|NOTICE)', base):
            licences.append(member.name)
        elif base == 'lean-toolchain':
            toolchains[read().strip()] += 1
        elif base == 'lake-manifest.json':
            try:
                for p in json.loads(read()).get('packages', []):
                    if p['name'] == 'mathlib':
                        mathlib[p.get('rev', '')[:8]] += 1
            except ValueError:
                counts['unreadable_manifests'] += 1
        if not base.endswith('.lean'):
            continue
        source = read()
        counts['files'] += 1
        counts['lines'] += source.count('\n')
        source = LINE_COMMENT.sub('', BLOCK_COMMENT.sub('', source))
        counts['sorry'] += len(re.findall(r'\bsorry\b', source))
        imports.update(i.split('.')[0] for i in IMPORT.findall(source))
        for decl in DECL.finditer(source):
            kind, name = decl.groups()
            counts[kind] += 1
            if kind not in DEFINITIONS:
                continue
            counts['definitions'] += 1
            if args.defs and name:
                end = NEXT_TOP_LEVEL.search(source, decl.end())
                text = re.sub(r'\s+', ' ', source[decl.start(1):end.start() if end else None]).strip()
                names[name.split('.')[-1]] += 1
                unnamed = text.replace(name, '_', 1)
                if len(unnamed) >= MIN_TEXT and 'nat_lit' not in unnamed:
                    texts.setdefault(hashlib.md5(unnamed.encode()).digest()[:8], (text[:200], member.name))
if git.wait() != 0:
    raise SystemExit('git archive failed')

counts['theorems'] = counts['theorem'] + counts['lemma']
if args.defs:
    with open(args.defs, 'wb') as f:
        pickle.dump((texts, dict(names)), f)
print(json.dumps(dict(clone=os.path.basename(os.path.normpath(args.clone)), folder=args.folder, counts=counts,
                      toolchains=toolchains.most_common(5), mathlib=mathlib.most_common(5),
                      licences=licences[:5], imports=imports.most_common(10))))
