"""The English that Lean writes (`Paclib/Tactic/English.lean`) as HTML and as Markdown."""
import html, re

# words in formulas that are not the names of variables
UPRIGHT = set("""mod min max gcd lcm log exp sin cos cot sup inf det tr rank adj diag sign dist deg none true false not and or xor if then else such that is the of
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
    """Without any marks, for searching."""
    return s.replace("$", "").replace("`", "")


# ---- proofs

def blocks_html(bs):
    out = []
    for b in bs:
        if "p" in b:
            out.append(f"<p>{markup(b['p'])}</p>")
        elif "step" in b:
            out.append(f"<div class=step><p><b>Step {b['step']}.</b> {markup(b['claim'])}</p>{why(b['proof'], blocks_html)}</div>")
        else:
            out.append("<ul>" + "".join(f"<li>{blocks_html(i)}</li>" for i in b["list"]) + "</ul>")
    return "".join(out)


def why(proof, write):
    return f"<div class=why>{write(proof)}</div>" if proof else ""


def blocks_md(bs, pad=""):
    """Markdown lines. What belongs to a step or a case is indented below it."""
    out = []
    for b in bs:
        if "p" in b:
            out += [pad + markdown(b["p"]), ""]
        elif "step" in b:
            ps = b["proof"]
            head = f"{pad}- **Step {b['step']}.** {markdown(b['claim'])}"
            if ps and "p" in ps[0]:
                head += " *Why:* " + markdown(ps[0]["p"])
                ps = ps[1:]
            out += [head, ""] + blocks_md(ps, pad + "  ")
        else:
            for i in b["list"]:
                rest = i
                head = pad + "- "
                if i and "p" in i[0]:
                    head += markdown(i[0]["p"])
                    rest = i[1:]
                out += [head, ""] + blocks_md(rest, pad + "  ")
    return out


def text_html(t):
    return "".join(f"<p>{markup(p)}</p>" for p in [" ".join(t["paras"])] if p) + ("<ul>" + "".join(f"<li>{markup(i)}</li>" for i in t["items"]) + "</ul>" if t["items"] else "")


def text_md(t):
    return [markdown(p) + "\n" for p in [" ".join(t["paras"])] if p] + [f"- {markdown(i)}" for i in t["items"]] + ([""] if t["items"] else [])
