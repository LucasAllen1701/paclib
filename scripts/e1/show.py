"""E1 batches: write each theorem's final line as `show T` followed by the final call (the owner's
style, 2026-12-16; `show T by …` itself does not parse as a tactic). T is the goal before the
final call, from `paclib shape`. Kept only where the file still compiles.

Usage: python3 scripts/e1/show.py MODULE
"""
import json, os, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import shape, ROOT  # noqa: E402


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    src = open(wp, "rb").read()
    d = shape(mod)
    edits = []
    for t in d["theorems"]:
        f = t["final"]
        if not f or f["word"] in ("show", "exact?"):
            continue
        items = [i for i in t["items"] if i]
        if len(items) >= 2 and items[-2]["word"] == "show":
            continue
        g = f["goal"]
        if "✝" in g or "?m" in g or "\n" in g:
            continue
        a = f["range"][0]
        ls = src.rfind(b"\n", 0, a) + 1
        ind = src[ls:a]
        if ind.strip():
            continue  # the final call is not on a line of its own
        edits.append(dict(start=a, end=a, text=f"show {g}\n".encode() + ind,
                          rec=dict(decl=t["decl"], line=t["line"])))
    kept = batch.apply_batch(mod, wp, edits)
    ids = {id(e) for e in kept}
    log = [dict(e["rec"], result="kept" if id(e) in ids else "reverted") for e in edits]
    os.makedirs("data/e1/show", exist_ok=True)
    json.dump(log, open(f"data/e1/show/{mod}.json", "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: show lines {len(kept)} of {len(edits)}")


if __name__ == "__main__":
    main()
