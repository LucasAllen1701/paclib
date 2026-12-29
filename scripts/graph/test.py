#!/usr/bin/env python3
"""Read `Examples.lean`, and compare what uses what with what has to come out. Then check the layers and the drawing.

Needs `lake build paclib`. It takes a few seconds and does not need Mathlib.
"""
import json, os, pathlib, re, subprocess, tempfile

import layers, run

HERE = pathlib.Path(__file__).resolve().parent

# name: (layer, used in the statement, used only in the proof or the definition)
WANT = {
    "Box": (0, "", ""), "double": (0, "", ""), "halve": (0, "", ""), "alone": (0, "", ""), "Even'": (0, "", ""), "Odd'": (0, "", ""),
    "double_eq": (1, "double", ""), "double_zero": (2, "double", "double_eq"), "double_one": (1, "double", ""), "simp_leaves_no_trace": (1, "double", ""),
    "hidden": (1, "double", ""), "Box.ne_zero": (1, "Box", ""),
    "halve_zero": (1, "halve", ""), "odd_one": (1, "Odd'", "Even'"),
    "Box.twice": (2, "Box", "double double_eq"), "Box.twice'": (2, "Box", "double double_eq"),
    "simp_finds": (3, "double", "double_zero"), "uses_hidden": (2, "double", "hidden"),
}


def check_drawing(uses, layer, at, bands):
    """Every edge goes up, every node is in the band of its layer, and no two nodes touch."""
    for n, ms in uses.items():
        assert layer[n] == max((layer[m] + 1 for m in ms), default=0), n
        assert (n in at) == (bool(ms) or any(n in k for k in uses.values())), n
        for m in ms:
            assert at[n][1] < at[m][1], (n, m)
    for n, (x, y) in at.items():
        assert bands[layer[n]][0] <= y <= bands[layer[n]][1], n
    assert all(a[1] > b[1] for a, b in zip(bands, bands[1:]))
    places = sorted(at.values())
    for i, (x, y) in enumerate(places):
        for u, v in places[i + 1:]:
            if u - x > 10:
                break
            assert (u - x) ** 2 + (v - y) ** 2 >= 100, ((x, y), (u, v))


def main():
    with tempfile.TemporaryDirectory() as d:
        env = {**os.environ, "LEAN_PATH": d}
        subprocess.run(["lake", "env", "lean", "-o", f"{d}/GraphExamples.olean", str(HERE / "Examples.lean")], cwd=run.ROOT, check=True)
        rows = run.read(["GraphExamples"], f"{d}/out.jsonl", env)
    said = {"text": {"paras": ["Let $x < 1$."], "items": ["`</script>`"]}, "proof": [{"p": "By `a`."}], "uses": [{"name": "a", "text": {"paras": ["$<!--$"], "items": []}}]}
    g = run.graph(rows, text=lambda r: "</script><!--", english=run.english([{"name": "GraphExamples.double_eq", **said}, {"name": "GraphExamples.alone", "error": "no"}]))
    ns = g["nodes"]
    short = [n["name"].removeprefix("GraphExamples.") for n in ns]
    names = lambda ids: " ".join(sorted(short[i] for i in ids))
    got = {s: (n["layer"], names(n["statement"]), names(n["rest"])) for s, n in zip(short, ns)}
    assert got == WANT, "\n".join(f"{n}:\n  got  {got.get(n)}\n  want {WANT.get(n)}" for n in {*got, *WANT} if got.get(n) != WANT.get(n))
    assert ns[short.index("Box")]["doc"].strip() == "A `structure` with `code`."
    assert [s for s, n in zip(short, ns) if n["at"] is None] == ["alone"]
    # the page has the data, and nothing in it can end the script
    html = run.page(g)
    data = re.search(r"const G = (.*);\n", html).group(1)
    assert json.loads(data) == json.loads(json.dumps(g)) and not re.search("</|<!", data)
    # the English is only where there is some
    assert [(s, n["english"], n["proof"], n["lemmas"]) for s, n in zip(short, ns) if "english" in n] == [
        ("double_eq", "<p>Let <i>x</i> &lt; 1.</p><ul><li><code>&lt;/script&gt;</code></li></ul>", "<p>By <code>a</code>.</p>", ["a"])]
    assert g["lemmas"] == {"a": "<p>&lt;!--</p>"}

    uses = {r["name"]: r["statement"] + r["rest"] for r in rows}
    big = {f"{l}.{i}": sorted({f"{l - 1}.{i * 7 % 40}", f"{l // 2}.{(i * 5 + l) % 40}"}) if l else [] for l in range(8) for i in range(40)}
    for u in (uses, big, {}, {"a": []}):
        layer = layers.layers(u)
        check_drawing(u, layer, *layers.place(u, layer))
    assert [round(v, 6) for v in layers.spread([0, 0, 0, 50], 4)] == [-4, 0, 4, 50]
    print("ok")


if __name__ == "__main__":
    main()
