"""The English that Lean writes (`Paclib/Tactic/English.lean`) as HTML and as Markdown."""
import html, re

# words in formulas that are not the names of variables
UPRIGHT = set("""mod min max gcd lcm log exp sin cos cot sup inf det tr rank ker im adj diag sign dist deg none true false not and or xor if then else such that is the of
Re Im Spec inl inr""".split())


def letter(t):
    """A letter for a function has its own name between the marks, and not the last part of the name in Lean."""
    shown, _, name = t.strip("\x02\x03").partition("\x04")
    return shown if name and re.fullmatch(r"[^\W\d_]'*", shown) and shown != name.split(".")[-1] else None


def code_html(t):
    shown, _, name = t.strip("\x02\x03").partition("\x04")
    return f'<code data-name="{html.escape(name)}">{html.escape(shown, quote=False)}</code>' if name else f"<code>{html.escape(t, quote=False)}</code>"


def letter_html(t):
    return f'<i data-name="{html.escape(t.strip(chr(2) + chr(3)).partition(chr(4))[2])}">{letter(t)}</i>'


def markup(s, code=code_html, esc=lambda t: html.escape(t, quote=False), italic=letter_html):
    """`$…$` is a formula, with `_{…}` and `^{…}` for what is below and above the line, and backquotes hold Lean. A name of Lean is
    between the characters 2 and 3, first as the text has it and then in full, with the character 4 between them. In HTML it is `<code data-name="Nat.add_comm">`,
    and `<i data-name="Submodule.mkQ">` for a letter.

    Words can come inside `_{…}`, so the braces are matched over all of the text."""
    out, stack = [], []
    for k, part in enumerate(re.split(r"(`[^`]*`|\$)", s)):
        if part.startswith("`"):
            out.append(code(part[1:-1]))
        elif part == "$":
            continue
        elif formula(s, part, k):
            for t in re.findall(r"\x02[^\x03]*\x03|[_^]\{|[{}]|[^\W\d_]+['′]*[₀-₉]*'*|\d+|.", part, flags=re.S):
                if t[0] == "\x02":  # a name of Lean
                    out.append(italic(t) if letter(t) else code(t))
                elif t in ("_{", "^{"):
                    tag = "sub" if t[0] == "_" else "sup"
                    out.append(f"<{tag}>")
                    stack.append(f"</{tag}>")
                elif t == "{":
                    out.append(t)
                    stack.append("}")
                elif t == "}":
                    out.append(stack.pop() if stack else t)
                elif t[0].isalpha() and t not in UPRIGHT and not t[0] in "ℕℤℚℝℂ":
                    out.append(f"<i>{esc(t)}</i>")
                else:
                    out.append(esc(t))
        else:
            out.append(esc(part))
    return "".join(out + stack[::-1])


def formula(s, part, k, seen={}):
    """Is part `k` of the split text between two `$`?"""
    if seen.get("s") != s:
        inside, marks = False, []
        for p in re.split(r"(`[^`]*`|\$)", s):
            inside ^= p == "$"
            marks.append(inside)
        seen.update(s=s, marks=marks)
    return seen["marks"][k]


def markdown(s):
    esc = lambda t: re.sub(r"([\\*_`\[\]~|#])", r"\\\1", html.escape(t, quote=False))
    return markup(s, code=lambda t: "`" + t.strip("\x02\x03").partition("\x04")[0] + "`", esc=esc, italic=lambda t: f"<i>{letter(t)}</i>")


def plain(s):
    """Without any marks, as in a block of code: `x^(n + 1)`. `plain` in `Paclib/Tactic/English/Render.lean` does the same."""
    s = re.sub("\x04[^\x03]*\x03|[\x02$`]", "", s)
    out, stack, i = "", [], 0
    while i < len(s):
        c = s[i]
        if c in "^_" and s[i + 1:i + 2] == "{":
            stack.append((True, out + c))
            out, i = "", i + 2
            continue
        if c == "{":
            stack.append((False, ""))
        if c == "}" and stack:
            power, start = stack.pop()
            if power:
                if out == "−1":
                    out, i = start[:-1] + "⁻¹", i + 1
                    continue
                one = len(out) == 1 or re.fullmatch(r"[A-Za-z0-9]*", out) or (out.startswith("⌊") and out.endswith("⌋") and out.count("⌊") == 1)
                out, i = start + (out if one else f"({out})"), i + 1
                continue
        out += c
        i += 1
    return out


# ---- formulas on their own line

# From how many characters a formula has its own line. What the proof still has to show was said before, so that has to be longer.
LONG, LONG_GOAL = 30, 50
RELATIONS = "=≠≤<≥>⊆⊂∈∉≡∣⟺"
DISPLAY = re.compile(r"(\bwe have|\b[Tt]hen|\bsuch that|\bshow that|,|, and) \$([^$`]*)\$((?: \(\d+\))?[.,])")


def relations(f):
    """How many relations there are outside of brackets and indices."""
    depth, n = 0, 0
    for c in f:
        depth += (c in "([{") - (c in ")]}")
        n += depth == 0 and c in RELATIONS
    return n


def displayed(s):
    """The text in parts `(is a formula, text)`: a long formula that ends a sentence or a part of one has its own line."""
    out, start = [], 0
    for m in DISPLAY.finditer(s):
        n, k = len(plain(m[2])), relations(m[2])
        if k and n >= (LONG_GOAL if m[1] == "show that" else LONG if k == 1 else LONG - 10):
            out += [(False, s[start:m.end(1)].strip()), (True, f"${m[2]}${m[3]}")]
            start = m.end()
    return out + ([(False, s[start:].strip())] if s[start:].strip() else [])


def para_html(s):
    return "".join(f"<div class=eq>{markup(t)}</div>" if eq else f"<p>{markup(t)}</p>" for eq, t in displayed(s))


def para_md(s, pad=""):
    return [l for eq, t in displayed(s) for l in (pad + ("> " if eq else "") + markdown(t), "")]


# ---- proofs

# The characters of a line, as in `Paclib/Tactic/English/Sentence.lean`. Lean only gives notes that fit.
WIDTH = 76


def chain_text(b):
    """The lines of a calculation, with the relations below each other and the notes at the end of the line."""
    lhs = plain(b["lhs"])
    start = 2 if b["tall"] else len(lhs) + 1
    ops = max(len(op) for op, _, _ in b["chain"])
    out = [lhs] if b["tall"] else []
    for k, (op, rhs, note) in enumerate(b["chain"]):
        l = (lhs + " " if k == 0 and not b["tall"] else " " * start) + op.ljust(ops) + " " + plain(rhs)
        out.append(l + (plain(note).rjust(WIDTH - len(l)) if note else ""))
    return out


def chain_html(b):
    rows = [f"<tr><td colspan=4>{markup(b['lhs'])}</td></tr>"] if b["tall"] else []
    for k, (op, rhs, note) in enumerate(b["chain"]):
        rows.append(f"<tr><td>{markup(b['lhs']) if k == 0 and not b['tall'] else ''}</td><td>{html.escape(op)}</td><td>{markup(rhs)}</td><td>{markup(note)}</td></tr>")
    return f"{para_html(b['lead'])}<div class=chain><table>{''.join(rows)}</table></div>"


def blocks_html(bs, top=True):
    out = []
    for k, b in enumerate(bs):
        if "p" in b:
            out.append(para_html(b["p"]))
        elif "claim" in b:
            out.append(f"<div class=part>{para_html(b['claim'])}{blocks_html(b['proof'], False)}</div>")
        elif "chain" in b:
            out.append(chain_html(b))
        elif top and k + 1 == len(bs) and not (k and bs[k - 1].get("p", "").endswith(":")):
            # the cases at the end of a proof are paragraphs
            out += [blocks_html(i, False) for i in b["list"]]
        else:
            out.append("<ul>" + "".join(f"<li>{blocks_html(i, False)}</li>" for i in b["list"]) + "</ul>")
    return "".join(out)


def blocks_md(bs, pad="", top=True):
    """Markdown lines. What belongs to a part or a case is indented below it."""
    out = []
    for k, b in enumerate(bs):
        if "p" in b:
            out += para_md(b["p"], pad)
        elif "claim" in b:
            out += items_md([[{"p": b["claim"]}, *b["proof"]]], pad)
        elif "chain" in b:
            out += [*para_md(b["lead"], pad), *(pad + l for l in ["```text", *chain_text(b), "```"]), ""]
        elif top and k + 1 == len(bs) and not (k and bs[k - 1].get("p", "").endswith(":")):
            for i in b["list"]:
                out += blocks_md(i, pad, False)
        else:
            out += items_md(b["list"], pad)
    return out


def items_md(items, pad):
    out = []
    for i in items:
        ls = blocks_md(i, pad + "  ", False)
        out += [pad + "- " + ls[0][len(pad) + 2:], *ls[1:]] if ls else []
    return out


def text_html(t):
    return "".join(para_html(p) for p in [" ".join(t["paras"])] if p) + ("<ul>" + "".join(f"<li>{markup(i)}</li>" for i in t["items"]) + "</ul>" if t["items"] else "")


def text_md(t):
    return [l for p in [" ".join(t["paras"])] if p for l in para_md(p)] + [f"- {markdown(i)}" for i in t["items"]] + ([""] if t["items"] else [])
