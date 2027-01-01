#!/usr/bin/env python3
"""Draw the graph of paclib in layers: which result uses which (docs/graph.md).

usage: run.py [--out FILE.html] [--json FILE.json] [--raw FILE.jsonl] [--english FILE.jsonl]

The bottom layer has the declarations that use nothing else of paclib. Every other one is one layer above the highest that it uses. Those that
are not linked to any other are drawn too, in an area at the side. The result is one HTML file, which opens in any browser and needs nothing
else. `--json` writes the graph itself. `--raw` keeps what Lean wrote. `--english` adds each statement and proof in English, from what `scripts/english/run.py --json` wrote.

Build first: `lake build Lemmas paclib`.

  python3 scripts/graph/run.py --out /tmp/paclib-graph.html

  python3 scripts/english/run.py --json /tmp/english.jsonl
  python3 scripts/graph/run.py --english /tmp/english.jsonl --out /tmp/paclib-graph.html
"""
import argparse, collections, importlib.util, json, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(HERE.parent / "english")]
import layers
import text as words

# the review check knows which modules are mathematics, and how to read a statement out of its file. Its script is called `run` too
spec = importlib.util.spec_from_file_location("review", ROOT / "scripts/review/run.py")
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)

EXE = ROOT / ".lake/build/bin/paclib"
SOURCE = "https://github.com/lucasallen1701/paclib/blob/main/"


def read(mods, out, env=None):
    """What Lean says about the declarations of the modules `mods`."""
    subprocess.run([str(EXE), "graph", "--out", str(out), *mods], cwd=ROOT, check=True, env=env or review.lean_env(ROOT))
    return [json.loads(l) for l in open(out)]


def source(d, root=ROOT):
    """The statement of a theorem as its file has it. For anything else, all of the declaration."""
    if d["kind"] == "theorem":
        return review.signature(d, flat=False)
    lines = open(root / (d["module"].replace(".", "/") + ".lean")).read().split("\n")[d["line"] - 1:d["end"]]
    return re.sub(r"\A(\s*(/--.*?-/|@\[[^\]]*\]))+\s*", "", "\n".join(lines), flags=re.S)


def english(rows):
    """What `scripts/english/run.py --json` wrote, as HTML: {name: (statement, proof, the lemmas that the proof uses)}, and {lemma: what it says}"""
    said, lemmas = {}, {}
    for r in rows:
        if "error" not in r:
            said[r["name"]] = (words.text_html(r["text"]), words.blocks_html(r.get("proof", [])), [u["name"] for u in r.get("uses", []) if "text" in u])
            lemmas.update({u["name"]: words.text_html(u["text"]) for u in r.get("uses", []) if "text" in u})
    return said, lemmas


def subject(module):
    """The folder of paclib that a module is in, in words: `Paclib.LinearAlgebra.Dual` is in `Linear Algebra`."""
    return re.sub(r"([a-z])([A-Z])", r"\1 \2", module.split(".")[1] if "." in module else module)


def graph(rows, text=source, english=({}, {})):
    """The graph as the page wants it. A node refers to others by their place in the list."""
    uses = {d["name"]: d["statement"] + d["rest"] for d in rows}
    layer = layers.layers(uses)
    at, bands = layers.place(uses, layer)
    alone = collections.defaultdict(list)
    for d in rows:
        if d["name"] not in at:
            alone[subject(d["module"])].append(d["name"])
    side, area, heads = layers.place_alone(alone, max((x + layers.GAP for x, _ in at.values()), default=0), bands[-1][0] if bands else 0)
    at.update(side)
    number = {d["name"]: i for i, d in enumerate(rows)}
    said, lemmas = english
    nodes = []
    for d in rows:
        n = d["name"]
        nodes.append({"name": re.sub(r"^(_private\..*?\.0\.)?(Paclib\.)?", "", n), "kind": d["kind"], "layer": layer[n],
                      "file": d["module"].replace(".", "/") + ".lean", "line": d["line"], "doc": d["doc"] or "", "lean": text(d),
                      "statement": [number[m] for m in d["statement"]], "rest": [number[m] for m in d["rest"]], "at": at[n]})
        if n in said:
            nodes[-1]["english"], nodes[-1]["proof"], nodes[-1]["lemmas"] = said[n]
    return {"source": SOURCE, "bands": bands, "alone": {"area": area, "heads": heads}, "nodes": nodes, "lemmas": lemmas}


def page(g):
    # `</script>` or `<!--` in a docstring would end the data
    data = json.dumps(g, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/").replace("<!", "\\u003c!")
    return (HERE / "page.html").read_text().replace("/*DATA*/null", data)


def summary(g):
    ns = g["nodes"]
    count = collections.Counter(n["layer"] for n in ns)
    used = {m for n in ns for m in n["statement"] + n["rest"]}
    alone = sum(not (n["statement"] or n["rest"] or i in used) for i, n in enumerate(ns))
    out = [f"{len(ns)} declarations ({sum(n['kind'] == 'theorem' for n in ns)} of them theorems), all of them drawn, {sum(len(n['statement']) + len(n['rest']) for n in ns)} links, {len(count)} layers"]
    out += [f"  layer {l}: {count[l]}" + (f", {alone} of them not linked to anything" if l == 0 else "") for l in sorted(count, reverse=True)]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=pathlib.Path)
    ap.add_argument("--json", type=pathlib.Path)
    ap.add_argument("--raw", type=pathlib.Path)
    ap.add_argument("--english", type=pathlib.Path)
    a = ap.parse_args()
    if not EXE.exists():
        sys.exit("build first: lake build Lemmas paclib")
    with tempfile.TemporaryDirectory() as tmp:
        g = graph(read(review.modules(ROOT)[1], a.raw or pathlib.Path(tmp) / "raw.jsonl"), english=english(map(json.loads, open(a.english))) if a.english else ({}, {}))
    if a.out:
        a.out.write_text(page(g))
    if a.json:
        a.json.write_text(json.dumps(g, ensure_ascii=False, indent=1) + "\n")
    print(summary(g))


if __name__ == "__main__":
    main()
