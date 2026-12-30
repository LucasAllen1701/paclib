"""The English that Lean writes (`Paclib/Tactic/English.lean`) as HTML and as Markdown."""
import html, re

# words in formulas that are not the names of variables
UPRIGHT = set("""mod min max gcd lcm log exp sin cos cot sup inf det tr rank ker im adj diag sign dist deg none true false not and or xor if then else such that is the of
Re Im Spec inl inr""".split())


def markup(s, code=lambda t: f"<code>{html.escape(t, quote=False)}</code>", esc=lambda t: html.escape(t, quote=False)):
    """`$…$` is a formula, with `_{…}` and `^{…}` for what is below and above the line, and backquotes hold Lean.

    Words can come inside `_{…}`, so the braces are matched over all of the text."""
    out, stack = [], []
    for k, part in enumerate(re.split(r"(`[^`]*`|\$)", s)):
        if part.startswith("`"):
            out.append(code(part[1:-1]))
        elif part == "$":
            continue
        elif formula(s, part, k):
            for t in re.findall(r"[_^]\{|[{}]|[^\W\d_]+['′]*[₀-₉]*'*|\d+|.", part, flags=re.S):
                if t in ("_{", "^{"):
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
    return markup(s, code=lambda t: "`" + t + "`", esc=esc)


def plain(s):
    """Without any marks, as in a block of code: `x^(n + 1)`. `plain` in `Paclib/Tactic/English/Render.lean` does the same."""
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
        if c not in "$`":
            out += c
        i += 1
    return out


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
    return f"<p>{markup(b['lead'])}</p><div class=chain><table>{''.join(rows)}</table></div>"


def blocks_html(bs, top=True):
    out = []
    for k, b in enumerate(bs):
        if "p" in b:
            out.append(f"<p>{markup(b['p'])}</p>")
        elif "claim" in b:
            out.append(f"<div class=part><p>{markup(b['claim'])}</p><div class=why>{blocks_html(b['proof'], False)}</div></div>")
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
            out += [pad + markdown(b["p"]), ""]
        elif "claim" in b:
            out += items_md([[{"p": b["claim"]}, *b["proof"]]], pad)
        elif "chain" in b:
            out += [pad + markdown(b["lead"]), "", *(pad + l for l in ["```text", *chain_text(b), "```"]), ""]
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
    return "".join(f"<p>{markup(p)}</p>" for p in [" ".join(t["paras"])] if p) + ("<ul>" + "".join(f"<li>{markup(i)}</li>" for i in t["items"]) + "</ul>" if t["items"] else "")


def text_md(t):
    return [markdown(p) + "\n" for p in [" ".join(t["paras"])] if p] + [f"- {markdown(i)}" for i in t["items"]] + ([""] if t["items"] else [])
