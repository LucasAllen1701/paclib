#!/usr/bin/env python3
"""Draw the graph of paclib in layers: which result uses which (docs/graph.md).

usage: run.py [--out FILE.html] [--json FILE.json] [--raw FILE.jsonl]

The bottom layer has the declarations that use nothing else of paclib. Every other one is one layer above the highest that it uses. The result is
one HTML file, which opens in any browser and needs nothing else. `--json` writes the graph itself. `--raw` keeps what Lean wrote.

Build first: `lake build Lemmas paclib`.

  python3 scripts/graph/run.py --out /tmp/paclib-graph.html
"""
import argparse, collections, importlib.util, json, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE)]
import layers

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


def graph(rows, text=source):
    """The graph as the page wants it. A node refers to others by their place in the list."""
    uses = {d["name"]: d["statement"] + d["rest"] for d in rows}
    layer = layers.layers(uses)
    at, bands = layers.place(uses, layer)
    number = {d["name"]: i for i, d in enumerate(rows)}
    nodes = []
    for d in rows:
        n = d["name"]
        nodes.append({"name": re.sub(r"^(_private\..*?\.0\.)?(Paclib\.)?", "", n), "kind": d["kind"], "layer": layer[n],
                      "file": d["module"].replace(".", "/") + ".lean", "line": d["line"], "doc": d["doc"] or "", "lean": text(d),
                      "statement": [number[m] for m in d["statement"]], "rest": [number[m] for m in d["rest"]], "at": at.get(n)})
    return {"source": SOURCE, "bands": bands, "nodes": nodes}


def page(g):
    # `</script>` or `<!--` in a docstring would end the data
    data = json.dumps(g, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    return (HERE / "page.html").read_text().replace("/*DATA*/null", data)


def summary(g):
    ns = g["nodes"]
    count = collections.Counter(n["layer"] for n in ns)
    alone = sum(n["at"] is None for n in ns)
    out = [f"{len(ns)} declarations, {sum(len(n['statement']) + len(n['rest']) for n in ns)} links, {len(count)} layers"]
    out += [f"  layer {l}: {count[l]}" + (f", {alone} of them not linked to anything" if l == 0 else "") for l in sorted(count, reverse=True)]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=pathlib.Path)
    ap.add_argument("--json", type=pathlib.Path)
    ap.add_argument("--raw", type=pathlib.Path)
    a = ap.parse_args()
    if not EXE.exists():
        sys.exit("build first: lake build Lemmas paclib")
    with tempfile.TemporaryDirectory() as tmp:
        g = graph(read(review.modules(ROOT)[1], a.raw or pathlib.Path(tmp) / "raw.jsonl"))
    if a.out:
        a.out.write_text(page(g))
    if a.json:
        a.json.write_text(json.dumps(g, ensure_ascii=False, indent=1) + "\n")
    print(summary(g))


if __name__ == "__main__":
    main()
