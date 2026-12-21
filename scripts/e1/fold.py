"""E1 batches: openers fold into the final term (SPEC §8, the owner's decisions of 2026-12-16/17).

A block that ends a proof (or a step's proof) and is one splitting tactic followed by one-call
pieces becomes one `exact` term with `(by …)` sub-terms:

* `ext x` + one call `c`          → `exact funext fun x => by c` (or `Set.ext`, `Finset.ext`,
  `List.ext_get?`…: the first that compiles; the ext lemma is found by trying)
* `constructor` + bullets `· cᵢ`  → `exact ⟨by c₁, by c₂⟩`
* `refine t` (`?_` holes) + bullets → `exact t` with the `?_` replaced in order by `(by cᵢ)`
* `use w` + one call or bullets    → `exact ⟨w, by c⟩` / `exact ⟨w, by c₁, by c₂⟩`
* `apply f` + bullets              → `exact f (by c₁) (by c₂)`
* `rw [rules] <;> · c` was turned into bullets by chains.py and is covered by `apply`-like folding
  only when the pieces are one call; otherwise it is left for the cut pass.

Each change is kept only if the file still compiles (scripts/e1/batch.py); a block whose first
form fails gets its next form in the next pass. Usage: python3 scripts/e1/fold.py MODULE
"""
import json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import ROOT  # noqa: E402
from chains import top_split, balanced  # noqa: E402

ONE = {"simp", "simp_all", "norm_num", "field_simp", "ring_nf", "ring", "omega", "lia", "linarith", "nlinarith",
       "decide", "grind", "positivity", "simp_arith", "push_cast", "norm_cast", "aesop", "tauto", "rfl", "simpa",
       "exact", "rwa", "rw", "exact_mod_cast", "assumption", "trivial", "contradiction", "gcongr", "bound",
       "fun_prop", "continuity", "measurability", "infer_instance", "native_decide", "abel", "group",
       "linear_combination", "exacts", "subst", "dsimp", "congr", "split", "left", "right", "constructor"}
EXT = ["funext fun {x} => by {c}", "Set.ext fun {x} => by {c}", "Finset.ext fun {x} => by {c}",
       "Function.funext_iff.mpr fun {x} => by {c}"]
OUT = "data/e1/fold"


def word(t):
    m = re.match(r"\s*([A-Za-z_'?!.]+)", t)
    return m.group(1) if m else ""


def one_call(t):
    t = t.strip()
    return (word(t) in ONE and balanced(t) and len(top_split(t.replace("<;>", "\x00"), ";")) == 1
            and "<;>" not in t and word(t) not in ("constructor", "left", "right", "split"))


def ind(line):
    return len(line) - len(line.lstrip(" "))


def blocks(lines):
    """Yield (i, j, indent): lines i..j-1 are the last items of a tactic block at that indent."""
    n = len(lines)
    for i, l in enumerate(lines):
        if not l.strip() or l.lstrip().startswith("--"):
            continue
        I = ind(l)
        items = [[i]]
        j = i + 1
        while j < n:
            lj = lines[j]
            if not lj.strip():
                j += 1
                continue
            if ind(lj) < I:
                break
            if ind(lj) == I:
                items.append([j])
            else:
                items[-1].append(j)
            j += 1
        # the block must end here (no sibling after the last item at a smaller indent check above)
        yield i, j, I, items


def fold_forms(lines, items, I):
    """Replacement forms (texts of the opener line at indent I) for one block, or []."""
    head = lines[items[0][0]].strip()
    if len(items[0]) != 1:
        return []
    rest = items[1:]
    # each later item one line, a one call or a bullet with a one-call body
    pieces = []
    bullets = True
    for it in rest:
        if len(it) != 1:
            return []
        t = lines[it[0]].strip()
        if t.startswith("· "):
            body = t[2:]
        else:
            bullets = False
            body = t
        if not one_call(body):
            return []
        pieces.append(body)
    if not pieces:
        # `ext x; c` on one line
        parts = top_split(head.replace("<;>", "\x00"), ";")
        if len(parts) == 2 and word(parts[0]) == "ext" and one_call(parts[1]):
            head, pieces, bullets = parts[0], [parts[1].strip()], False
        else:
            return []
    w = word(head)
    by = [f"by {p}" for p in pieces]
    if w == "ext" and len(pieces) == 1 and not bullets:
        vs = head.split()[1:]
        if len(vs) != 1 or not re.fullmatch(r"[^\s⟨⟩()]+", vs[0]):
            return []
        return [f"exact {f.format(x=vs[0], c=pieces[0])}" for f in EXT]
    if w == "constructor" and head == "constructor" and bullets and len(pieces) >= 2:
        return ["exact ⟨" + ", ".join(by) + "⟩"]
    if w in ("use", "exists") and (bullets or len(pieces) == 1):
        ws = head[len(w):].strip()
        return [f"exact ⟨{ws}, " + ", ".join(by) + "⟩"]
    if w in ("refine", "refine'") and bullets:
        t = head[len(w):].strip()
        hole = "?_" if w == "refine" else "_"
        if w == "refine" and t.count("?_") == len(pieces):
            out = t
            for b in by:
                out = out.replace("?_", f"({b})", 1)
            return [f"exact {out}"]
        return []
    if w == "apply" and bullets and len(pieces) >= 1:
        f = head[len(w):].strip()
        return [f"exact {f} " + " ".join(f"({b})" for b in by), f"refine {f} " + " ".join(f"({b})" for b in by)]
    return []


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    tried = {}
    log = []
    for _ in range(6):
        src = open(wp, "rb").read().decode()
        lines = src.split("\n")
        offs = [0]
        for l in lines:
            offs.append(offs[-1] + len(l.encode()) + 1)
        edits, used, occ = [], set(), {}
        for i, j, I, items in blocks(lines):
            if i in used:
                continue
            forms = fold_forms(lines, items, I)
            if not forms:
                continue
            key = "\n".join(lines[i:j])
            occ[key] = occ.get(key, 0) + 1
            key = f"{key}#{occ[key]}"
            k = tried.get(key, 0)
            if k >= len(forms):
                continue
            tried[key] = k + 1
            last = max(x for it in items for x in it)
            used.update(range(i, last + 1))
            a = offs[i] + I
            b = offs[last] + len(lines[last].encode())
            edits.append(dict(start=a, end=b, text=forms[k].encode(), old=key.rsplit("#", 1)[0].strip()))
        if not edits:
            break
        kept = batch.apply_batch(mod, wp, edits)
        kid = {id(e) for e in kept}
        for e in edits:
            if id(e) not in kid:
                log.append(dict(old=e["old"], new=e["text"].decode(), result="reverted", error=e.get("error", "")))
        for e in kept:
            log.append(dict(old=e["old"], new=e["text"].decode()))
            print(f"fold: {e['old'][:60]!r} -> {e['text'].decode()[:90]!r}", flush=True)
    os.makedirs(OUT, exist_ok=True)
    json.dump(log, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: {sum(1 for x in log if 'result' not in x)} blocks folded")


if __name__ == "__main__":
    main()
