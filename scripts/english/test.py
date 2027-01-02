#!/usr/bin/env python3
"""Put `Examples.lean` in English, and compare it with what has to come out. Then check the HTML and the Markdown.

Needs `lake build paclib`. It takes a few seconds and does not need Mathlib. `--write` writes what comes out into `expected.md`: read the
difference before you commit it.
"""
import os, pathlib, shutil, subprocess, sys, tempfile

import run, text

HERE = pathlib.Path(__file__).resolve().parent
EXPECTED = HERE / "expected.md"
MODULE = "EnglishExamples"


def check_text():
    same = {
        "Let $f(x_{1}) ≤ 2$": ("Let <i>f</i>(<i>x</i><sub>1</sub>) ≤ 2", "Let <i>f</i>(<i>x</i><sub>1</sub>) ≤ 2"),
        # words inside a formula, below the line
        "$∑_{i ∈ $the set of `foo`$} i$": ("∑<sub><i>i</i> ∈ the set of <code>foo</code></sub> <i>i</i>", "∑<sub><i>i</i> ∈ the set of `foo`</sub> <i>i</i>"),
        # brackets that belong to the formula
        "${x | x mod 2 = 0}^{c}$": ("{<i>x</i> | <i>x</i> mod 2 = 0}<sup><i>c</i></sup>", "{<i>x</i> \\| <i>x</i> mod 2 = 0}<sup><i>c</i></sup>"),
        "$a < b$ & `a < b`": ("<i>a</i> &lt; <i>b</i> &amp; <code>a &lt; b</code>", "<i>a</i> &lt; <i>b</i> &amp; `a < b`"),
        "$x''$ in $ℝ$": ("<i>x''</i> in ℝ", "<i>x''</i> in ℝ"),
    }
    for s, (h, m) in same.items():
        assert text.markup(s) == h, (s, text.markup(s), h)
        assert text.markdown(s) == m, (s, text.markdown(s), m)
    # a part with its own list, and cases at the end, which are paragraphs
    bs = [{"claim": "A.", "proof": [{"p": "B."}, {"list": [[{"p": "C."}], [{"p": "D."}]]}]}, {"p": "E."}, {"list": [[{"p": "F."}], [{"p": "G."}]]}]
    assert text.blocks_html(bs) == ("<div class=part><p>A.</p><p>B.</p><ul><li><p>C.</p></li><li><p>D.</p></li></ul></div>"
                                    "<p>E.</p><p>F.</p><p>G.</p>"), text.blocks_html(bs)
    assert text.blocks_md(bs) == ["- A.", "", "  B.", "", "  - C.", "", "  - D.", "", "E.", "", "F.", "", "G.", ""], text.blocks_md(bs)
    # after a colon they are a list
    bs = [{"p": "Both:"}, {"list": [[{"p": "F."}], [{"p": "G."}]]}]
    assert text.blocks_md(bs) == ["Both:", "", "- F.", "", "- G.", ""], text.blocks_md(bs)
    # the relations of a calculation are below each other, and its notes end at the right side of the page
    c = {"chain": [["≤", "$(b + 1)^{2}$", "(since $a ≤ b$)"], ["=", "$⌊n/k⌋$.", ""]], "lead": "We have", "lhs": "$a^{2}$", "tall": False}
    ls = text.chain_text(c)
    assert ls[0].startswith("a^2 ≤ (b + 1)^2 ") and ls[0].endswith("(since a ≤ b)") and len(ls[0]) == text.WIDTH, ls
    assert text.chain_html(c).startswith("<p>We have</p><div class=chain><table><tr><td><i>a</i><sup>2</sup></td><td>≤</td>"), text.chain_html(c)
    assert ls[1].index("=") == ls[0].index("≤") and ls[1].endswith("= ⌊n/k⌋."), ls


def check_names():
    """A name of Lean has its full name with it in HTML, and only there."""
    s = "By \x60\x02Nat.add_comm\x04Nat.add_comm\x03\x60, $(\x02map\x04List.map\x03 f)^{2}$"
    assert text.markup(s) == ('By <code data-name="Nat.add_comm">Nat.add_comm</code>, (<code data-name="List.map">map</code> <i>f</i>)<sup>2</sup>'), text.markup(s)
    assert text.markdown(s) == "By `Nat.add_comm`, (`map` <i>f</i>)<sup>2</sup>", text.markdown(s)
    assert text.plain(s) == "By Nat.add_comm, (map f)^2", text.plain(s)
    # a letter for a function looks like a variable
    s = "$\x02T\x04LinearMap.lsmul\x03_{t}^{n}(x)$"
    assert text.markup(s) == '<i data-name="LinearMap.lsmul">T</i><sub><i>t</i></sub><sup><i>n</i></sup>(<i>x</i>)', text.markup(s)
    assert text.markdown(s) == "<i>T</i><sub><i>t</i></sub><sup><i>n</i></sup>(<i>x</i>)", text.markdown(s)


def check_display():
    """Long formulas have their own line, and short ones stay in the sentence."""
    long = "$(a + b) · (c + d) = a · c + a · d + b · c + b · d$"
    assert text.displayed(f"Then {long}. We have $a = b$.") == [(False, "Then"), (True, long + "."), (False, "We have $a = b$.")]
    # a number for the formula, and what goes on after it
    assert text.displayed(f"Since for all $x ∈ M$, we have {long} (1), by theorem `t`") == [
        (False, "Since for all $x ∈ M$, we have"), (True, long + " (1),"), (False, "by theorem `t`")]
    # the claim was there before, so it has to be longer
    assert text.displayed(f"It remains to show that $(a + b) · (c + d) = e · f$.") == [(False, "It remains to show that $(a + b) · (c + d) = e · f$.")]
    # not in the middle of a part of a sentence, and not without a relation
    for s in (f"Since {long} and $a < b$, we stop.", "We have $f(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)$."):
        assert text.displayed(s) == [(False, s)], s
    assert text.para_html(f"Then {long}.").startswith("<p>Then</p><div class=eq>(<i>a</i>")
    assert text.para_md(f"Then {long}.")[2].startswith("> (<i>a</i>")


def examples():
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(HERE / "Examples.lean", f"{d}/{MODULE}.lean")
        env = {**os.environ, "LEAN_PATH": d, "PACLIB_SOURCE_ROOT": d}
        subprocess.run(["lake", "env", "lean", "-o", f"{d}/{MODULE}.olean", str(HERE / "Examples.lean")], cwd=run.ROOT, check=True)
        rows, err = run.english([MODULE], f"{d}/s.jsonl", env)
        assert not err, err
        found, bad = run.proofs([MODULE], env, 1)
        assert not bad, bad
    return [{**r, **found.get(r["name"], {})} for r in rows]


def main():
    check_text()
    check_names()
    check_display()
    rows = examples()
    got = "\n".join(l for r in rows for l in run.markdown(r, "")).replace(MODULE + ".", "")
    if sys.argv[1:] == ["--write"]:
        EXPECTED.write_text(got)
    want = EXPECTED.read_text()
    if got != want:
        import difflib
        sys.exit("\n".join(difflib.unified_diff(want.split("\n"), got.split("\n"), "expected", "now", lineterm="")))
    assert not any(r.get("failed") or "error" in r for r in rows), rows
    assert not any(run.strangers(r) for r in rows if "proof" in r), [run.strangers(r) for r in rows if "proof" in r]
    # only what has no phrase on purpose stays in Lean
    missing = {n for r in rows for n, _ in r["missing"]}
    assert missing == {f"{MODULE}.{n}" for n in ("twice", "tri", "Box", "Small", "Tree", "Tree.leaf", "Tree.node", "Tree.size")} | {"Membership", "HasSubset", "Nat.le"}, missing
    print("ok")


if __name__ == "__main__":
    main()
