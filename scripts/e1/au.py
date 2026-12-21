"""E1 batches: lemmas from sibling theorems by proof anti-unification (SPEC §8, gold set).

`paclib proofau --top MODULE` anti-unifies the proofs of the file's theorems pairwise (whole
proofs). A generalisation is used when

* both theorems are instances of it, and each hypothesis it adds is proved in each of them by one
  call (`rfl`, `decide`, `simp`, `grind`);
* its printed statement elaborates back to the same statement;
* one call proves it (`intros; grind [L]` or `simp [L]`, L the lemma constants of the
  generalised proof, pruned): route (b) of SPEC §8.

Then `theorem e1_N : S := by <call>` goes before the first of the two theorems, and each of them
is proved by `apply e1_N <its values> (by <call>)…`. Kept only if the file compiles with both uses
(scripts/e1/batch.py). Each theorem is used in at most one generalisation, largest first.

Usage: python3 scripts/e1/au.py MODULE   (writes data/e1/au/MODULE.json)
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import shape, ROOT  # noqa: E402

OUT = "data/e1/au"


def run_au(mod):
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    out = f"/tmp/e1-au-{mod}.json"
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "proofau", "--top", "--max", "1000000",
                        "--pairs", os.environ.get("E1_AU_PAIRS", "3000"), "--out", out]
                       + work.lean_args(mod) + [mod], env=env, capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(out):
        print(f"proofau failed:\n{r.stdout[-1500:]}{r.stderr[-1500:]}")
        return None
    return json.load(open(out))


def args_for(r, side):
    calls = iter(r["hypCalls"])
    out = []
    for v in r["values"]:
        if v["prop"]:
            c = next(calls)[0 if side == 1 else 1]
            out.append(f"(by {c})")
        else:
            t = v["v1" if side == 1 else "v2"]
            if t.startswith("‹") or t == "?":
                return None
            out.append("(" + " ".join(t.split()) + ")")
    return out


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    j = run_au(mod)
    log = dict(module=mod, found=[], used=[])
    if j is None:
        log["error"] = "proofau failed"
    else:
        q = [r for r in j["results"] if r["d1"] != r["d2"] and r["siblingsOk"] and r["hypCalls"]
             and all(a != "-" and b != "-" for a, b in r["hypCalls"])]
        log["found"] = [dict(d1=r["d1"], d2=r["d2"], size=r["size1"], holes=r["holes"], statement=r["statement"],
                             roundTrip=r["roundTrip"], hypCalls=r["hypCalls"], proof=r["lemmaProof"]) for r in q]
        good = sorted([r for r in q if r["roundTrip"] and r["lemmaProof"]], key=lambda r: -r["size1"])
        src = open(wp, "rb").read()
        n = 1 + max([int(x) for x in re.findall(rb"\b(?:lemma|theorem) e1_(\d+)", src)] or [0])
        T = {t["decl"]: t for t in shape(mod)["theorems"]}
        used, edits = set(), []
        for r in good:
            if r["d1"] in used or r["d2"] in used or r["d1"] not in T or r["d2"] not in T:
                continue
            a1, a2 = args_for(r, 1), args_for(r, 2)
            if a1 is None or a2 is None:
                continue
            name = f"e1_{n}"
            n += 1
            stmt = "\n".join("    " + l for l in r["statement"].split("\n"))
            first = min(T[r["d1"]]["range"][0], T[r["d2"]]["range"][0])
            # the lemma goes before the declaration that holds the first proof
            ds = [m.start() + 1 for m in batch.DECL.finditer(src) if m.start() < first]
            at = ds[-1] if ds else 0
            text = f"theorem {name} :\n{stmt} := by\n  {r['lemmaProof']}\n\n".encode()
            edits.append(dict(start=at, end=at, text=text, group=name, rec=dict(lemma=name, d1=r["d1"], d2=r["d2"])))
            for d, a in ((r["d1"], a1), (r["d2"], a2)):
                ra, rb = T[d]["range"]
                edits.append(dict(start=ra, end=rb, text=f"by\n  apply {name} {' '.join(a)}".encode(), group=name,
                                  rec=dict(lemma=name, use=d)))
            used |= {r["d1"], r["d2"]}
        kept = batch.apply_batch(mod, wp, edits) if edits else []
        log["used"] = [e["rec"] for e in kept]
        for e in kept:
            print("au:", e["rec"], flush=True)
    os.makedirs(OUT, exist_ok=True)
    json.dump(log, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: {len(log['found'])} generalisations found, {len({e['lemma'] for e in log['used']})} used")


if __name__ == "__main__":
    main()
