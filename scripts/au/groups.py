#!/usr/bin/env python3
"""A2, the merge-only antiunifier: the flagged groups of one H-form file, with their sites.

The antiunifier merges only within the groups the C1 flagger finds (docs/A1.md §7). This script
flags the H-form file itself, so that spans are in its own text:

  1. the M1d extraction of the file under ROOT (`paclib tactics` with PACLIB_SOURCE_ROOT) and the
     M1d sorry filter;
  2. the C1 groups (scripts/c1/flag.py's rules): families from the M4a Stage A census of the
     file's corpus (statements are unchanged by H-form, so the census members are the same), and
     M1c sequence candidates with two or more non-overlapping occurrences of at least 80
     characters. Unlike flag.py, a sequence lying inside one family's members stays a group of its
     own, since its occurrences are what the antiunifier compares;
  3. the *sites* of each group: a family's members (theorem units), and for a sequence the
     main-chain step each occurrence sits in, as the antiunifier's units name it (the step's name
     and which step of that name it is; `""` for the theorem's final lines).

usage: groups.py MODULE ROOT OUT.json   (ROOT: the source root of the H-form file, .lake/a1/in)
"""
import collections, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "m1c"))
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
import imports as impgraph  # noqa: E402
import compress as m1c  # noqa: E402
import work  # noqa: E402

MIN_OCC = 80
HAVE = "Lean.Parser.Tactic.tacticHave__"
HAVE_NAME = re.compile(r"have\s+([^\s:(\[{]+)?")


def step_sites(src, rec):
    """The main-chain steps of a theorem: [(start, stop, name, occ)], from its top-level tactics."""
    out, seen = [], collections.Counter()
    if not rec["seqs"]:
        return out
    for s, e, kind in rec["seqs"][0]:
        if kind != HAVE:
            continue
        m = HAVE_NAME.match(src[s:e].decode("utf-8", "replace"))
        name = m.group(1) if m and m.group(1) else "this"
        out.append((s, e, name, seen[name]))
        seen[name] += 1
    return out


def main():
    mod, root, out = sys.argv[1:4]
    tmp = os.path.join(".lake", "a2", "groups", mod)
    shutil.rmtree(tmp, ignore_errors=True)
    raw, data = os.path.join(tmp, "raw"), os.path.join(tmp, "data")
    os.makedirs(raw)
    rc, errors, _, _ = work.extract(mod, root, raw)
    assert rc == 0 and errors == 0, f"{mod}: extraction failed ({errors} errors)"
    # the H-form file is read from ROOT by the filter and the loader
    impgraph.ROOTS.insert(0, root)
    lst = os.path.join(tmp, "list")
    open(lst, "w").write(mod + "\n")
    subprocess.run([sys.executable, "-c",
                    "import sys, runpy; sys.path.insert(0, %r); import imports; imports.ROOTS.insert(0, %r);"
                    "sys.argv = ['filter.py', %r, %r, %r]; runpy.run_path(%r, run_name='__main__')"
                    % (os.path.join(HERE, "..", "m1c"), root, lst, raw, data,
                       os.path.join(HERE, "..", "m1d", "filter.py"))],
                   check=True, stdout=subprocess.DEVNULL)
    census = json.load(open(os.path.join("data", "m1d", work.corpus_of(mod), "census.json")))
    files, thms = m1c.load(data, [mod])
    f = files[0]
    recs = {json.loads(l)["name"]: json.loads(l) for l in open(os.path.join(data, f"{mod}.tactics.jsonl"), encoding="utf-8")}
    by_name = {t.name: t for t in thms}
    groups = []
    for fi, fam in enumerate(census["families"]):
        ts = [by_name[n] for n in fam["members"] if n in by_name]
        if len(ts) >= 2:
            groups.append({"kind": "family", "family": fi, "lgg": fam["lgg"],
                           "members": [t.name for t in ts], "spans": [[t.start, t.stop] for t in ts],
                           "chars": sum(t.src_size for t in ts)})
    pool = []
    for c in m1c.sequence_candidates(files, 6, False, 3).values():
        occs = sorted(((t, s, e, text) for (t, s, e, a, text) in c.occs if m1c.size(text) >= MIN_OCC),
                      key=lambda o: o[1])
        keep, last = [], -1
        for o in occs:
            if o[1] >= last:
                keep.append(o)
                last = o[2]
        if len(keep) >= 2:
            pool.append((sum(m1c.size(o[3]) for o in keep), keep))
    pool.sort(key=lambda p: (-p[0], p[1][0][1]))
    taken = []
    for _, occs in pool:
        occs = [o for o in occs if all(o[2] <= a or o[1] >= b for a, b in taken)]
        if len(occs) < 2:
            continue
        taken += [(o[1], o[2]) for o in occs]
        sites = []
        for t, s, e, _ in occs:
            site = [t.name, "", 0]
            for a, b, name, k in step_sites(f.src, recs[t.name]):
                if a <= s and e <= b:
                    site = [t.name, name, k]
            sites.append(site)
        groups.append({"kind": "sequence", "text": m1c.collapse(occs[0][3]),
                       "occurrences": [{"theorem": o[0].name, "start": o[1], "stop": o[2]} for o in occs],
                       "sites": sites, "chars": sum(m1c.size(o[3]) for o in occs)})
    for i, g in enumerate(groups):
        g["id"] = i
    json.dump({"module": mod, "root": root, "groups": groups}, open(out, "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: {sum(g['kind'] == 'family' for g in groups)} families, "
          f"{sum(g['kind'] == 'sequence' for g in groups)} sequences")


if __name__ == "__main__":
    main()
