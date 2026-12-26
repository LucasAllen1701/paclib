#!/usr/bin/env python3
"""A5, step 2: statements shared within and across projects.

Reads the `paclib same --all` output of each project (same_all.py) and groups statements by key
(the same up to renaming of binders and universes, A4's rule). Reports, for each group, the projects
and files of its members and whether its statement mentions only Mathlib and Lean (a candidate for
paclib's library, SPEC §9.1).

usage: cross.py --out FILE.json [--lean FILE.lean [--only PREFIX]] NAME=DIR... [--sources DIR...]

--lean writes the Mathlib-only statements that occur at least twice, one per line, as
`theorem NAME : STATEMENT := by`, for scripts/exact/check.py (the exact? rule).
"""
import argparse, collections, glob, json, os, re

# Modules that are Lean, its standard libraries or Mathlib (and the packages Mathlib brings)
LIBS = ("Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets",
        "ImportGraph", "LeanSearchClient")


def is_lib(mod):
    return mod.split(".")[0] in LIBS


def load(name, d):
    out = {}
    for f in sorted(glob.glob(os.path.join(d, "*.json"))):
        if os.path.basename(f).startswith("_"):
            continue
        out[os.path.basename(f)[:-5]] = json.load(open(f))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--lean", help="write the Mathlib-only statements here, for the exact? check")
    ap.add_argument("--sources", nargs="*", default=[], metavar="DIR",
                    help="output of `paclib stmts --print KEYS`, for the statements it printed as source")
    ap.add_argument("--only", default="", help="for --lean: only groups with a project whose name starts so")
    ap.add_argument("projects", nargs="+")
    a = ap.parse_args()
    groups = {}
    stats = {}
    for spec in a.projects:
        name, d = spec.split("=", 1)
        files = load(name, d)
        st = collections.Counter(files=len(files))
        for mod, j in files.items():
            for k, v in j["statements"].items():
                st[k] += v
            for g in j["groups"]:
                G = groups.setdefault(g["key"], dict(key=g["key"], display=g["display"],
                                                     source=g.get("sourceRoot") or g["source"],
                                                     names=[c["name"] for c in g.get("names") or []],
                                                     same=[c["name"] for c in g.get("names") or [] if c.get("same")],
                                                     lib=True, members=[]))
                if not G["source"]:
                    G["source"] = g.get("sourceRoot") or g.get("source")
                G["lib"] = G["lib"] and not g["own"] and all(is_lib(m) for m in g["mods"])
                for m in g["members"]:
                    G["members"].append(dict(project=name, mod=mod, kind=m["kind"], decl=m["decl"],
                                             step=m.get("step", ""), size=m.get("size")))
        stats[name] = st
    multi = [G for G in groups.values() if len(G["members"]) >= 2]
    for G in multi:
        G["projects"] = sorted({m["project"] for m in G["members"]})
        G["files"] = sorted({(m["project"], m["mod"]) for m in G["members"]})
    summary = collections.Counter()
    for G in multi:
        span = "projects" if len(G["projects"]) > 1 else ("files" if len(G["files"]) > 1 else "file")
        summary[f"groups across {span}"] += 1
        summary[f"members across {span}"] += len(G["members"])
        if G["lib"]:
            summary[f"Mathlib-only groups across {span}"] += 1
        if G["same"]:
            summary[f"groups whose statement Mathlib/Lean already has, by name"] += 1
    multi.sort(key=lambda G: (-len(G["projects"]), -len(G["files"]), -len(G["members"])))
    for d in a.sources:
        printed = {g["key"]: g["source"] for j in load("", d).values() for g in j["groups"] if g["source"]}
        for G in multi:
            G["source"] = G["source"] or printed.get(G["key"])
    json.dump(dict(stats=stats, summary=summary, groups=multi), open(a.out, "w"), indent=1,
              ensure_ascii=False)
    for k, v in stats.items():
        print(k, dict(v))
    for k, v in sorted(summary.items()):
        print(f"{k}: {v}")
    if a.lean:
        with open(a.lean, "w") as f:
            f.write("import Mathlib\n\n")
            for i, G in enumerate(G for G in multi if G["lib"]
                                   and any(p.startswith(a.only) for p in G["projects"])):
                if not G["source"]:
                    continue  # the statement does not print back to source (A4: such groups are not factored)
                s = re.sub(r"\s+", " ", G["source"]).strip()
                f.write(f"/-- {G['key']}: {len(G['members'])} members in {len(G['files'])} files -/\n")
                if "#" in s:
                    f.write("open Finset in\n")  # the notation #S for Finset.card
                f.write(f"theorem a5_{i}_{G['key']} : {s} := by\n  sorry\n\n")


if __name__ == "__main__":
    main()
