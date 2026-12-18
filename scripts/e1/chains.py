"""E1 batches: `t <;> u` chains (SPEC §8, the owner's decision of 2026-12-17).

`t <;> u` is `t` followed by one bullet per goal of `t`, each running `u`.

* When `t` is a case split, the chain stays a split: if the tail `u` is itself a chain
  (`norm_num […] <;> decide`), it is replaced by one call where one closes every arm
  (tried: each part of the tail alone, `grind`, `simp_all`, `omega`, `decide`, `norm_num`).
* When `t` and `u` are both automation calls, one call that closes it all is tried first
  (`t` alone, each part of `u` alone, `grind`, `simp_all`, `omega`, `decide`).
* Otherwise the chain is expanded into `t` and bullets `· u`, one per goal; the number of goals
  is found by trying 1, 2, 3, then 4 bullets (1 bullet is written without the bullet).

Only chains that sit on one line are handled, either as a tactic line of their own or after
`:= by ` on a step's line. Each change is kept only if the file still compiles
(scripts/e1/batch.py); passes repeat while something changes, so a chain left inside a bullet is
expanded in the next pass. Usage: python3 scripts/e1/chains.py MODULE
"""
import json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402
from shape import ROOT  # noqa: E402

SPLITS = {"cases", "rcases", "induction", "interval_cases", "fin_cases", "split_ifs", "by_cases", "obtain",
          "match", "split", "cases'", "induction'", "rcases'", "mod_cases"}
AUTO = {"simp", "simp_all", "norm_num", "field_simp", "ring_nf", "ring", "omega", "lia", "linarith", "nlinarith",
        "decide", "grind", "positivity", "simp_arith", "push_cast", "norm_cast", "aesop", "tauto", "rfl", "dsimp"}
OUT = "data/e1/chains"


def top_split(text, sep="<;>"):
    """Split at top-level occurrences of sep (outside brackets and strings)."""
    parts, depth, cur, i = [], 0, [], 0
    while i < len(text):
        ch = text[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        if depth == 0 and text.startswith(sep, i):
            parts.append("".join(cur).strip())
            cur = []
            i += len(sep)
            continue
        cur.append(ch)
        i += 1
    parts.append("".join(cur).strip())
    return parts


def balanced(text):
    depth = 0
    for ch in text:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def word(t):
    m = re.match(r"\s*([A-Za-z_'?!]+)", t)
    return m.group(1) if m else ""


def chains(src):
    """(start, end, indent, text, after_by, block) of each chain: the byte range of the tactic text.
    A chain may run over several lines (the owner's decision of 2026-12-18): a line that ends with
    `<;>`, or is followed by a more indented line that starts with `<;>`, continues. When the
    continuation is a bullet block (`t <;>` then `· …` lines), block holds those lines."""
    out = []
    lines = src.split(b"\n")
    offs = [0]
    for l in lines:
        offs.append(offs[-1] + len(l) + 1)
    ind_of = lambda t: len(t) - len(t.lstrip(" "))
    i = 0
    while i < len(lines):
        s = lines[i].decode("utf-8", "replace")
        if "<;>" not in s or s.lstrip().startswith("--"):
            i += 1
            continue
        # a chain whose first part starts on an earlier line (`rw [a,` / `b] <;> …`)
        st = i
        def depth(ls):
            d = 0
            for ch in "\n".join(ls).split("<;>")[0]:
                d += ch in "([{⟨"
                d -= ch in ")]}⟩"
            return d
        while st > 0 and depth([x.decode("utf-8", "replace") for x in lines[st:i + 1]]) < 0:
            st -= 1
        if st < i and (out and out[-1][1] > offs[st]):
            i += 1
            continue
        parts = [x.decode("utf-8", "replace") for x in lines[st:i + 1]]
        s = parts[0]
        j, block = i, None
        while j + 1 < len(lines):
            nx = lines[j + 1].decode("utf-8", "replace")
            if not nx.strip() or ind_of(nx) <= ind_of(s):
                break
            if parts[-1].rstrip().endswith("<;>") and nx.lstrip().startswith("· "):
                # a bullet block as the tail: the bullet and its more indented lines
                bc = ind_of(nx)
                k = j + 2
                while k < len(lines) and (not lines[k].strip() or ind_of(lines[k].decode("utf-8", "replace")) > bc):
                    k += 1
                block = [x.decode("utf-8", "replace") for x in lines[j + 1:k]]
                j = k - 1
                break
            if parts[-1].rstrip().endswith("<;>") or nx.lstrip().startswith("<;>"):
                j += 1
                parts.append(nx)
            else:
                break
        end = offs[j] + len(lines[j])
        joined = " ".join(p.strip() for p in parts)
        if block is not None:
            joined = joined.rstrip()
            if joined.endswith("<;>"):
                joined = joined[:-3].rstrip()
        m = re.search(r":=\s*by\s+(.*)$", s)
        if m and "<;>" in (m.group(1) + (" <;>" if block else "")):
            a = len(s[:m.start(1)].encode())
            ind = len(s) - len(s.lstrip())
            body = joined[joined.index(m.group(1)[:20]):] if m.group(1)[:20] in joined else joined
            out.append((offs[st] + a, end, " " * (ind + 2), body, True, block))
        elif not re.search(r":=\s*by\b|\bby\s*$|=>|fun\b", s):
            t = joined.lstrip()
            if t.startswith("· "):
                t = t[2:]
            ind = len(s) - len(s.lstrip()) + (2 if s.lstrip().startswith("· ") else 0)
            a = len(s[:ind].encode())
            out.append((offs[st] + a, end, " " * ind, t, False, block))
        i = j + 1
    return out


def block_candidates(head, block, ind, after_by, n_try):
    """`t <;>` followed by a bullet block: `t` then n copies of the block, n = 1…4."""
    if n_try >= 4:
        return None
    n = n_try + 1
    bc = min(len(x) - len(x.lstrip(" ")) for x in block if x.strip())
    body = [x[bc:] if x.strip() else "" for x in block]
    lines = [head] + [b for _ in range(n) for b in body]
    if after_by:
        return "\n" + "\n".join(ind + l if l else "" for l in lines)
    return lines[0] + "".join("\n" + (ind + l if l else "") for l in lines[1:])


def candidates(text, ind, after_by, n_try):
    """Replacement texts for one chain, by attempt number."""
    if not balanced(text) or len(top_split(text.replace("<;>", "\x00"), ";")) > 1:
        return None
    parts = top_split(text)
    if len(parts) < 2 or any(not p for p in parts):
        return None
    # leading splits stay together (`cases u <;> cases v <;> grind` is a split)
    k = 0
    while k < len(parts) - 1 and word(parts[k]) in SPLITS:
        k += 1
    head, tail = (" <;> ".join(parts[:k]), parts[k:]) if k else (parts[0], parts[1:])
    if k:
        if len(tail) < 2:
            return None
        opts = tail + ["grind", "simp_all", "omega", "decide", "norm_num"]
        if n_try < len(opts):
            return f"{head} <;> {opts[n_try]}"
        # no one call closes every arm: expand the first split into bullets, each running the rest
        # of the chain (the owner's decision of 2026-12-18); the bullets are chains for the next pass
        n_try -= len(opts)
        if n_try >= 4:
            return None
        n = n_try + 1
        rest = " <;> ".join(parts[1:])
        lines = [parts[0]] + ([rest] if n == 1 else [f"· {rest}"] * n)
        if after_by:
            return "\n" + "\n".join(ind + l for l in lines)
        return lines[0] + "".join("\n" + ind + l for l in lines[1:])
    # an automation call with an automation tail: first try one call that closes it all
    merges = []
    if word(head) in AUTO and all(word(t) in AUTO for t in tail):
        merges = [head] + [t for t in tail if t != head] + ["grind", "simp_all", "omega", "decide"]
    if n_try < len(merges):
        return merges[n_try]
    n_try -= len(merges)
    if n_try >= 4:
        return None
    n = n_try + 1
    rest = " <;> ".join(tail)
    if after_by:
        lines = [head] + ([rest] if n == 1 else [f"· {rest}"] * n)
        return "\n" + "\n".join(ind + l for l in lines)
    lines = [head] + ([rest] if n == 1 else [f"· {rest}"] * n)
    return lines[0] + "".join("\n" + ind + l for l in lines[1:])


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    log = []
    tried = {}
    for _ in range(12):
        src = open(wp, "rb").read()
        edits, occ = [], {}
        for a, b, ind, text, after_by, block in chains(src):
            occ[text] = occ.get(text, 0) + 1
            key = f"{text}#{occ[text]}"
            k = tried.get(key, 0)
            if block is not None:
                new = block_candidates(text, block, ind, after_by, k) if balanced(text) else None
            else:
                new = candidates(text, ind, after_by, k)
            if new is None:
                continue
            tried[key] = k + 1
            edits.append(dict(start=a, end=b, text=new.encode(), old=text))
        if not edits:
            break
        kept = batch.apply_batch(mod, wp, edits)
        kid = {id(e) for e in kept}
        for e in edits:
            if id(e) not in kid:
                log.append(dict(old=e["old"], new=e["text"].decode(), result="reverted", error=e.get("error", "")))
        for e in kept:
            log.append(dict(old=e["old"], new=e["text"].decode()))
            print(f"chain: {e['old'][:70]!r} -> {e['text'].decode()[:90]!r}", flush=True)

    os.makedirs(OUT, exist_ok=True)
    json.dump(log, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: {sum(1 for x in log if 'result' not in x)} chains rewritten")


if __name__ == "__main__":
    main()
