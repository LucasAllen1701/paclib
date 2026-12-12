"""Import graph of Mathlib (from the `import` lines of the sources), used by M1c to choose
imports for the learned tactic library that are upstream of every corpus module."""
import glob, os, re, sys
from functools import lru_cache

ROOTS = [".lake/packages/mathlib", ".lake/packages/batteries", ".lake/packages/aesop",
         ".lake/packages/Qq", ".lake/packages/proofwidgets", ".lake/packages/plausible",
         ".lake/packages/LeanSearchClient", ".lake/packages/importGraph", "."]
# corpora fetched by the M1d scripts (scripts/m1d/fetch.sh), each a checkout at a pinned commit
ROOTS += sorted(glob.glob(".lake/corpora/*"))
IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([\w.'«»-]+)", re.M)

def source(mod):
    rel = mod.replace(".", "/") + ".lean"
    for r in ROOTS:
        p = os.path.join(r, rel)
        if os.path.exists(p):
            return p
    return None

@lru_cache(maxsize=None)
def imports(mod):
    p = source(mod)
    if p is None:
        return ()
    head = open(p, encoding="utf-8").read().split("\n/-!", 1)[0]
    # `«…»` only escapes a name component (Analysis.Misc.«Real-EReal-ENNReal»); lists use plain names
    return tuple(m.replace("«", "").replace("»", "") for m in IMPORT.findall(head))

def closure(mods):
    seen, stack = set(), list(mods)
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(imports(m))
    return seen

if __name__ == "__main__":
    corpus = set(open("scripts/m1c/corpus.txt").read().split())
    for m in sys.argv[1:]:
        bad = closure([m]) & corpus
        print(m, "OK" if not bad else f"imports corpus modules: {sorted(bad)[:3]} ({len(bad)})")
