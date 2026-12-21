"""E1 batches: prepare each proof for the reshaping passes (SPEC §8, the owner's decisions of
2026-12-18, step 1 of the recursive procedure). Text rewrites at every depth, each kept only if
the file still compiles (scripts/e1/batch.py):

* **names:** an anonymous `have : T := …` / `have := …` becomes `have h_aN …`, and `by_contra!` /
  `by_contra` without a name becomes `by_contra! h_cN`; the `this` it bound is renamed in its
  scope. `_` in `rintro`/`obtain`/`rcases` patterns becomes a name (`h_pN`), so that statements
  printed later contain no inaccessible `x✝`.
* **refine':** `refine' t` becomes `refine t` with its `_` holes as `?_` (not `fun _ =>` binders).
* **case arms:** `induction x` / `cases x` followed by `case c args => …` arms becomes
  `induction x with | c args => …`.
* **simp only + exact:** `simp only [L]; exact t` (one line, or two lines that end a block)
  becomes the one call `simpa only [L] using t`; `convert! L` then `simp` (ending a block)
  becomes `simpa using L`.
* **lets first:** a `let`/`set` line moves up over the `have`/`obtain` steps before it.
* **use/ext to refine** (decision 8, before more openers): `use w` becomes `refine ⟨w, ?_⟩`,
  `ext x` becomes `refine funext fun x => ?_` (then `Set.ext`, `Finset.ext`).
* **unfold first** (decision 5): an `unfold f` (no `at`) that is not the last tactic of its block
  is deleted when the proof still compiles without it.

Usage: python3 scripts/e1/prep.py MODULE. Writes data/e1/prep/MODULE.json.
"""
import json, os, re, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import batch  # noqa: E402

ROOT = ".lake/e1/src"
OUT = "data/e1/prep"
OPENERS = {"constructor", "refine", "refine'", "use", "exists", "ext", "apply", "intro", "rintro", "rcases",
           "obtain", "cases", "induction", "by_cases", "split_ifs", "unfold", "simp_rw", "rw", "show", "funext",
           "·", "by_contra", "by_contra!", "suffices", "calc", "convert", "convert!", "left", "right", "exists"}


def indent(l):
    return len(l) - len(l.lstrip(" "))


def word(t):
    t = t.lstrip()
    if t.startswith("· "):
        t = t[2:].lstrip()
    m = re.match(r"([A-Za-z_'?!]+)", t)
    return m.group(1) if m else t[:1]


def scope_end(lines, i, col):
    """First line after i that is outdented below col (blank lines and comments skipped)."""
    j = i + 1
    while j < len(lines):
        l = lines[j]
        if l.strip() and not l.strip().startswith("--") and indent(l) < col:
            break
        if re.match(r"(theorem|lemma|def|example|instance|abbrev|noncomputable|@\[|end\b|section|namespace)", l):
            break
        j += 1
    return j


def own_proof_end(lines, i, col):
    """Lines right after i that are indented more than col: the line's own proof."""
    j = i + 1
    while j < len(lines) and (not lines[j].strip() or indent(lines[j]) > col):
        j += 1
    return j


def sub_this(text, new):
    return re.sub(r"(?<![\w'.✝])this(?![\w'])", new, text)


def fresh(prefix, used):
    i = 1
    while f"{prefix}{i}" in used:
        i += 1
    used.add(f"{prefix}{i}")
    return f"{prefix}{i}"


def edits_names(lines, used):
    """Anonymous haves and by_contra: name them, rename `this` in scope. One edit per binding,
    covering the lines from the binding to the end of its scope."""
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        pre = ""
        if s.startswith("· "):
            pre, s = "· ", s[2:]
        col = len(l) - len(s)
        m = re.match(r"(have|haveI)\s*(:(?!=)|:=)", s)
        m2 = re.match(r"(by_contra!?|by_contra')\s*$", s)
        if not (m or m2):
            continue
        if m:
            nm = fresh("h_a", used)
            first = l[:col] + s[:len(m.group(1))] + f" {nm} " + s[len(m.group(1)):].lstrip()
            body_from = own_proof_end(lines, i, col)
        else:
            nm = fresh("h_c", used)
            first = l[:col] + f"{m2.group(1)} {nm}"
            body_from = i + 1
        end = scope_end(lines, i, col)
        # stop at the next binding of `this` among the siblings
        j = body_from
        while j < end:
            t = lines[j].lstrip()
            if indent(lines[j]) == col and re.match(r"(have|haveI)\s*(:(?!=)|:=)|by_contra|suffices\s*:", t):
                break
            j += 1
        new = [first] + lines[i + 1:body_from] + [sub_this(x, nm) for x in lines[body_from:j]]
        out.append(("name", i, j, new, f"{s[:50]} -> {nm}"))
    return out


def edits_patterns(lines, used):
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        if not re.match(r"(·\s*)?(rintro|obtain|rcases)\b", s):
            continue
        if not re.search(r"[⟨|(]\s*_\s*[⟩|),]|[⟨|(,]\s*_\s*[⟩|)]", s):
            continue
        new = re.sub(r"(?<=[⟨|(,])(\s*)_(?=\s*[⟩|),])", lambda m_: m_.group(1) + fresh("h_p", used), s)
        if new != s:
            out.append(("pattern", i, i + 1, [l[:len(l) - len(s)] + new], s[:60]))
    return out


def refine_holes(t):
    """`_` holes of a `refine'` term as `?_`, except binders of `fun`/`λ`/`∀`/`∃`."""
    out, i, binder = [], 0, 0
    while i < len(t):
        if re.match(r"(fun|λ|∀|∃)\b", t[i:]) and (i == 0 or not (t[i - 1].isalnum() or t[i - 1] == "_")):
            binder += 1
        if t.startswith("=>", i) or t.startswith("↦", i) or (t[i] == "," and binder):
            binder = max(0, binder - 1)
        if t[i] == "_" and (i == 0 or not (t[i - 1].isalnum() or t[i - 1] in "_?'.")) and \
                (i + 1 == len(t) or not (t[i + 1].isalnum() or t[i + 1] in "_'")) and not binder:
            out.append("?_")
        else:
            out.append(t[i])
        i += 1
    return "".join(out)


def edits_refine(lines):
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        pre = "· " if s.startswith("· ") else ""
        s2 = s[len(pre):]
        if not s2.startswith("refine' "):
            continue
        new = l[:len(l) - len(s)] + pre + "refine " + refine_holes(s2[len("refine' "):])
        out.append(("refine'", i, i + 1, [new], s2[:60]))
    return out


def edits_case_arms(lines):
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        if not re.match(r"(induction|cases)\s+\S.*$", s) or " with" in s or "<;>" in s or s.rstrip().endswith("by"):
            continue
        col = indent(l)
        j = i + 1
        arms = []
        while j < len(lines):
            t = lines[j]
            if not t.strip():
                j += 1
                continue
            if indent(t) != col:
                break
            m = re.match(r"case\s+(.*?)\s*=>\s*(.*)$", t.strip())
            if not m:
                break
            k = own_proof_end(lines, j, col)
            arms.append((m.group(1), m.group(2), lines[j + 1:k]))
            j = k
        if len(arms) < 1 or j < len(lines) and lines[j].strip() and indent(lines[j]) == col:
            continue
        new = [l.rstrip() + " with"]
        for tag, first, rest in arms:
            new.append(" " * col + f"| {tag} =>" + (f" {first}" if first else ""))
            new.extend(rest)
        out.append(("case arms", i, j, new, s[:60]))
    return out


def balanced_prefix(t):
    """The longest prefix of t with balanced brackets, stopping at an unmatched closer."""
    d = 0
    for k, ch in enumerate(t):
        if ch in "([{⟨":
            d += 1
        elif ch in ")]}⟩":
            if d == 0:
                return t[:k]
            d -= 1
    return t


def edits_simpa(lines):
    out = []
    for i, l in enumerate(lines):
        # one line: `simp only [L]; exact t` (also inside `(by …)`)
        m = re.search(r"simp only (\[[^\]\n]*\])\s*;\s*exact\s+", l)
        if m:
            rest = l[m.end():]
            term = balanced_prefix(rest).rstrip()
            if term:
                new = l[:m.start()] + f"simpa only {m.group(1)} using {term}" + rest[len(term):]
                out.append(("simpa", i, i + 1, [new], l.strip()[:60]))
                continue
        s = l.lstrip()
        col = indent(l)
        if i + 1 >= len(lines):
            continue
        n = lines[i + 1]
        end = i + 2
        last = end >= len(lines) or not lines[end].strip() or indent(lines[end]) < col
        if not last or indent(n) != col:
            continue
        m1 = re.fullmatch(r"(·\s*)?simp only (\[[^\]]*\])", s.rstrip())
        m2 = re.fullmatch(r"exact\s+(.*)", n.strip())
        if m1 and m2:
            out.append(("simpa", i, i + 2, [l[:col] + (m1.group(1) or "") + f"simpa only {m1.group(2)} using {m2.group(1)}"],
                        s[:60]))
            continue
        m1 = re.fullmatch(r"(·\s*)?convert!\s+(\S.*)", s.rstrip())
        if m1 and n.strip() in ("simp", "simp_all") and "using" not in m1.group(2):
            out.append(("simpa", i, i + 2, [l[:col] + (m1.group(1) or "") + f"simpa using {m1.group(2)}"], s[:60]))
    return out


def edits_lets(lines):
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        if not re.match(r"(let|set)\s+\S", s):
            continue
        col = indent(l)
        k = own_proof_end(lines, i, col)
        j = i
        while j - 1 >= 0 and lines[j - 1].strip() and indent(lines[j - 1]) >= col:
            # the start of the previous sibling
            p = j - 1
            while p >= 0 and indent(lines[p]) > col:
                p -= 1
            if p < 0 or indent(lines[p]) != col or not re.match(r"(have|obtain|haveI)\b", lines[p].lstrip()):
                break
            j = p
        if j < i:
            out.append(("let first", j, k, lines[i:k] + lines[j:i], s[:60]))
    return out


def edits_refine_openers(lines, tried):
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        pre = "· " if s.startswith("· ") else ""
        s2 = s[len(pre):]
        col = indent(l) + len(pre)
        j = i + 1
        while j < len(lines) and not lines[j].strip():
            j += 1
        if j >= len(lines) or indent(lines[j]) != col:
            continue
        nxt = word(lines[j])
        k2 = scope_end(lines, i, col)
        more = sum(1 for x in lines[j:k2] if x.strip() and indent(x) == col)
        if not (nxt in OPENERS or more >= 2):
            continue
        m = re.fullmatch(r"(use|exists)\s+(.+)", s2.rstrip())
        if m and "<;>" not in m.group(2):
            out.append(("use", i, i + 1, [[l[:indent(l)] + pre + f"refine ⟨{m.group(2)}, ?_⟩"]], s2[:60]))
            continue
        m = re.fullmatch(r"ext\s+([\w'₀-₉]+)", s2.rstrip())
        if m:
            x = m.group(1)
            forms = [f"refine {f} fun {x} => ?_" for f in ("funext", "Set.ext", "Finset.ext")]
            out.append(("ext", i, i + 1, [[l[:indent(l)] + pre + f] for f in forms], s2[:60]))
    return out


def edits_unfold(lines):
    out = []
    for i, l in enumerate(lines):
        s = l.lstrip()
        if not re.fullmatch(r"(unfold|delta)\s+[^\n]+", s.rstrip()) or " at " in s or "<;>" in s:
            continue
        col = indent(l)
        j = i + 1
        while j < len(lines) and not lines[j].strip():
            j += 1
        if j >= len(lines) or indent(lines[j]) != col:
            continue
        out.append(("unfold", i, i + 1, [], s[:60]))
    return out


def main():
    mod = sys.argv[1]
    wp = os.path.join(ROOT, work.rel(mod))
    log, tried = [], {}
    for rnd in range(8):
        src = open(wp, "rb").read().decode()
        lines = src.split("\n")
        offs = [0]
        for l in lines:
            offs.append(offs[-1] + len(l.encode()) + 1)
        used = set(re.findall(r"\bh_[acp]\d+\b", src))
        cands = (edits_names(lines, used) + edits_patterns(lines, used) + edits_refine(lines) +
                 edits_case_arms(lines) + edits_simpa(lines) + edits_lets(lines) + edits_refine_openers(lines, tried) +
                 edits_unfold(lines))
        edits, occ, last = [], {}, -1
        cands.sort(key=lambda c: (c[1], -c[2]))
        for kind, i, j, new, info in cands:
            if i < last:
                continue  # overlaps a candidate taken this round: wait for the next round
            forms = new if (new and isinstance(new[0], list)) else [new]
            key0 = kind + "\n" + "\n".join(lines[i:j])
            occ[key0] = occ.get(key0, 0) + 1
            key = f"{key0}#{occ[key0]}"
            k = tried.get(key, 0)
            if k >= len(forms):
                continue
            tried[key] = k + 1
            last = j
            text = "\n".join(forms[k])
            a = offs[i]
            b = offs[j] - 1 if j < len(lines) else len(src.encode())
            if not forms[k]:  # a deletion: drop the line with its newline
                b = offs[j]
                text = ""
            edits.append(dict(start=a, end=b, text=text.encode(),
                              rec=dict(kind=kind, line=i + 1, info=info, round=rnd + 1)))
        if not edits:
            break
        kept = batch.apply_batch(mod, wp, edits)
        kid = {id(e) for e in kept}
        for e in edits:
            r = dict(e["rec"], result="kept" if id(e) in kid else "reverted")
            log.append(r)
            print(f"prep {r['kind']} line {r['line']}: {r['result']}  [{r['info']}]" +
                  (f"  error: {r.get('error', '')[:120]}" if r["result"] == "reverted" else ""), flush=True)
        if not kept and rnd >= 2:
            break
    os.makedirs(OUT, exist_ok=True)
    json.dump(log, open(f"{OUT}/{mod}.json", "w"), indent=1, ensure_ascii=False)
    print(f"{mod}: prep kept {sum(1 for r in log if r['result'] == 'kept')} of {len(log)}")


if __name__ == "__main__":
    main()
