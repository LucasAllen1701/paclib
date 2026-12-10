"""Import graph of Mathlib (from the `import` lines of the sources), used by M1c to choose
imports for the learned tactic library that are upstream of every corpus module."""
import os, re, sys
from functools import lru_cache

ROOTS = [".lake/packages/mathlib", ".lake/packages/batteries", ".lake/packages/aesop",
         ".lake/packages/Qq", ".lake/packages/proofwidgets", ".lake/packages/plausible",
         ".lake/packages/LeanSearchClient", ".lake/packages/importGraph", "."]
IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([\w.']+)", re.M)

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
    return tuple(IMPORT.findall(head))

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
