#!/usr/bin/env python3
"""A1 held-out set, step 3: show one file's flagged groups with their instances, as the H-form
file of step 2 has them (families: the member declarations; sequences: each occurrence with the
lines before it, from the original file, whose offsets the flags use).

usage: view.py MODULE [GROUP ...]   (groups numbered from 0 in flag order)
"""
import json, re, sys, os

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "..", "c1"))
import work  # noqa: E402

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|instance|abbrev)\s+([^\s:(\[{]+)", re.M)


def decls(src):
    ms = list(DECL.finditer(src))
    out = {}
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(src)
        out.setdefault(m.group(1), src[m.start():end].rstrip())
    return out


def find(ds, full):
    parts = full.split(".")
    for k in range(len(parts)):
        n = ".".join(parts[k:])
        if n in ds:
            return ds[n]
    return None


def main():
    mod = sys.argv[1]
    want = {int(x) for x in sys.argv[2:]}
    corpus = work.corpus_of(mod)
    g = [f for f in json.load(open(f"data/c1/flags-{corpus}.json"))["files"] if f["module"] == mod][0]["groups"]
    h = open(f".lake/heldout/in/{work.rel(mod)}", encoding="utf-8").read()
    o = open(work.orig_path(mod), encoding="utf-8").read().encode()
    ds = decls(h)
    for i, x in enumerate(g):
        if want and i not in want:
            continue
        print(f"\n======== group {i}: {x['kind']} ({x['chars']} chars)")
        if x["kind"] == "family":
            print("lgg:", x["lgg"])
            for m in x["members"]:
                d = find(ds, m)
                print(f"--- {m}\n{d[:1500] if d else '?? not found'}")
        else:
            print("text:", x["text"][:400])
            for oc in x["occurrences"]:
                pre = o[:oc["start"]].decode("utf-8", "replace").splitlines()[-3:]
                print(f"--- in {oc['theorem']}:\n  " + "\n  ".join(pre)[-500:])


main()
