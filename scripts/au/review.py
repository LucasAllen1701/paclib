#!/usr/bin/env python3
"""A1 piece 5: the blind review's sheet (criterion (4) of SPEC §8, A1).

Collects every kept lemma (per file, data/a1/lemmas/MODULE.json; across files,
data/a1/cross-lemmas.json), or a random 40 when there are more, in a random order (fixed seed),
and writes the sheet the project owner reviews: each lemma's statement, its file and the
theorems that use it. Nothing on the sheet says how a lemma was found or proved, or whether it
matches a gold lemma; that is kept apart, in the key.

usage: review.py [--seed N] [--a2-heldout]
Writes data/a1/review.md (the sheet) and data/a1/review-key.json (the key); with --a2-heldout,
the same from the A2 held-out run, in data/a2/heldout/.
"""
import argparse, glob, json, os, random, re

ap = argparse.ArgumentParser()
ap.add_argument("--seed", type=int, default=2026)
ap.add_argument("--a2-heldout", action="store_true",
                help="A2 piece 3: the kept lemmas of the held-out run (data/a2/heldout)")
a = ap.parse_args()
DATA = "data/a2/heldout" if a.a2_heldout else "data/a1"
TITLE = "A2 blind review (held-out run)" if a.a2_heldout else "A1 blind review"
items = []
for p in sorted(glob.glob(f"{DATA}/lemmas/*.json")):
    d = json.load(open(p))
    for x in d["lemmas"]:
        if x["result"].startswith("kept"):
            # its uses in the final file: a lemma whose instances a later lemma took is used only in
            # that lemma's proof
            src = open(os.path.join(".lake/e1/src", d["module"].replace(".", "/") + ".lean"), encoding="utf-8").read()
            users = []
            for blk in re.split(r"\n(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                                r"(?:theorem|lemma|def|instance|abbrev) ", src)[1:]:
                n = re.match(r"[^\s:({\[]*", blk).group(0)
                if n != x["lemma"] and re.search(r"(?<![\w'])" + re.escape(x["lemma"]) + r"(?![\w'])", blk):
                    users.append(n if n not in {y["lemma"] for y in d["lemmas"]} else f"the proof of {n}")
            items.append(dict(name=x["lemma"], statement=x["statement"], route=x["route"], files=[d["module"]],
                              users=users, uses=x.get("finalUses")))
if not a.a2_heldout and os.path.exists("data/a1/cross-lemmas.json"):
    for x in json.load(open("data/a1/cross-lemmas.json"))["lemmas"]:
        if x["result"].startswith("kept"):
            items.append(dict(name=x["lemma"], statement=x["statement"], route=x["route"] + " (across files)",
                              files=sorted({u[0] for u in x["uses"]}), users=sorted({u[1] for u in x["uses"]}),
                              uses=len(x["uses"])))
rng = random.Random(a.seed)
rng.shuffle(items)
items = items[:40]
def stmt_line(x):
    s = x["statement"].strip()
    s = s[1:].strip() if s.startswith(":") else s
    # a statement with its binders before the colon, `(n : ℕ) (h : 0 < n) : T`
    return f"theorem {x['name']} {s}" if s[:1] in "({[⦃" else f"theorem {x['name']} : {s}"


lines = [f"# {TITLE}", "",
         "For each lemma: would you keep it in the file (yes or no)? Order is random; nothing here says",
         "how a lemma was found or whether it matches a gold lemma.", ""]
for i, x in enumerate(items, 1):
    lines += [f"## {i}. `{x['name']}`", "",
              f"File: {', '.join(f.split('.')[-1] for f in x['files'])}. Used in: {', '.join(x['users'])}.", "",
              "```lean", stmt_line(x), "```", "", "Keep?", ""]
open(f"{DATA}/review.md", "w").write("\n".join(lines))
json.dump([dict(i=i, **x) for i, x in enumerate(items, 1)], open(f"{DATA}/review-key.json", "w"), indent=1,
          ensure_ascii=False)
print(f"{len(items)} lemmas")
