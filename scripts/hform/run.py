#!/usr/bin/env python3
"""Put the proofs of Lean files into H-form (SPEC §6).

Give it files or folders. For each file it

1. finds the theorems that are not in H-form (`paclib census`);
2. rewrites them with the H-formalizer (`paclib hform`, the procedure of SPEC §6.1), which checks each new proof in Lean;
3. puts the new proofs into the file, and keeps the ones with which the whole file still compiles;
4. checks that every theorem is still there with the same statement, and otherwise puts the file back as it was;
5. repeats while there is progress;
6. names the steps with the naming tool (`paclib steps`, SPEC §6.3): `have h1 : 0 < a ^ n` becomes `have h_pow_pos : 0 < a ^ n`. This is done in
   every proof of the file, also in those that were in H-form already. Only names that say nothing are replaced (`h1`, `this`, `s_2`), so a name that
   a person chose stays;
7. lists the theorems it could not finish, with the reason.

Only proofs are changed. A proof that is already in H-form gets no change but the names of its steps. What is left over is for a person or for the skill in
docs/skills/h-form. The files may be anywhere, as long as this project's Mathlib has what they import.

Only the proof that a theorem's outermost `by` starts is looked at (for a proof that is a term, its first `by` block).

Build first: `lake build paclib`, and the modules that the files import.

Usage: python3 scripts/hform/run.py [--check] [--names all|no] [--exclude PATH] [--jobs N] [--log FILE] [-Dopt=v ...] PATH...
  --check     change nothing, only list the theorems that are not in H-form
  --names     `all`: replace every step's name, also one that a person chose. `no`: leave the names alone
  --exclude   leave out a file or folder (can be repeated)
Exits with 1 if a theorem is not in H-form at the end, or if a file could not be read.
"""
import argparse, concurrent.futures, json, os, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "..", "e1"), os.path.join(HERE, "..", "c1")]
import batch  # noqa: E402
import work  # noqa: E402
from hform import run_capped  # noqa: E402  (scripts/e1/hform.py)

EXE = ".lake/build/bin/paclib"
ROUNDS = 3
SECONDS = 900  # for one run of the tool on one file


def lean_files(paths, exclude):
    out = []
    for p in paths:
        if os.path.isdir(p):
            for d, ds, fs in os.walk(p):
                ds[:] = [x for x in ds if not x.startswith(".")]
                out += [os.path.join(d, f) for f in fs if f.endswith(".lean") and not f.endswith(".e1tmp.lean")]
        elif p.endswith(".lean") and os.path.exists(p):
            out.append(p)
        else:
            sys.exit(f"{p} is not a Lean file or a folder")
    skip = [os.path.normpath(e) for e in exclude]
    out = sorted(set(os.path.normpath(p) for p in out))
    return [p for p in out if not any(p == e or p.startswith(e + os.sep) for e in skip)]


def locate(path):
    """(source root, module name) of a file: relative to the project if it is inside it, else to its own folder."""
    rel = os.path.relpath(path)
    root = "." if not rel.startswith("..") else os.path.dirname(os.path.abspath(path))
    return root, os.path.relpath(path, root)[:-5].replace(os.sep, ".")


def tool(path, args, opts):
    """Run a `paclib` command on one file, under a cap on memory and time. (its JSON output, or None; the error)"""
    root, mod = locate(path)
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, "out.json")
        rc, err = run_capped(["timeout", "-k", "5", str(SECONDS), "lake", "env", EXE] + args + ["--out", out] + opts + [mod],
                             dict(os.environ, PACLIB_SOURCE_ROOT=root, PACLIB_HF_V2="1"), quiet=True)
        if rc != 0 or not os.path.exists(out):
            return None, {-9: "it used too much memory", 124: "it took too long"}.get(rc) or err.strip()[-600:]
        return json.load(open(out)), ""


def census(path, opts):
    c, err = tool(path, ["census", "--no-closure", "--max-prove", "0"], opts)
    if c is None:
        return None, err
    if c["elabErrors"]:
        return None, f"it does not compile ({c['elabErrors']} errors)"
    bad = {}
    for h in c["hformList"]:
        why = h["why"] if not h["hform"] else "no `show` after the steps" if h["showMissing"] else ""
        if why and not h["sorry"]:
            bad[h["theorem"]] = why
    return {"total": len(c["hformList"]), "bad": bad, "statements": sorted(map(tuple, c["statements"]))}, ""


def rewrite(path, names, opts):
    """New proofs for the theorems `names`: one run for the file, and one per theorem if that fails."""
    with tempfile.TemporaryDirectory() as tmp:
        def run(ns):
            only = os.path.join(tmp, "only")
            open(only, "w").write("".join(n + "\n" for n in ns))
            return tool(path, ["hform", "--only", only], opts)
        j, err = run(names)
        if j is not None:
            return j["theorems"]
        if len(names) == 1:
            return [{"theorem": names[0], "ok": False, "why": err}]
        out = []
        for n in names:
            j, err = run([n])
            out += j["theorems"] if j is not None else [{"theorem": n, "ok": False, "why": err}]
        return out


def edit_of(src, t):
    """The new proof as an edit. A proof that starts on the line of its `by` is indented like a new block."""
    a = t["start"]
    ls = src.rfind(b"\n", 0, a) + 1
    line = src[ls:a].decode()
    first = src[a:t["end"]].decode()[2:]
    col = t["col"] if first.lstrip(" ").startswith("\n") else len(line) - len(line.lstrip(" ")) + 2
    lines = [l for x in t["lines"] for l in x.split("\n")]
    return {"start": a, "end": t["end"], "theorem": t["theorem"],
            "text": ("by\n" + "\n".join((" " * col + l).rstrip() for l in lines)).encode()}


def name_steps(path, mode, statements, opts):
    """Name the steps of every proof in the file. (steps named, the theorems whose steps could not be renamed, an error)"""
    j, err = tool(path, ["steps"] + (["--all"] if mode == "all" else []), opts)
    if j is None:
        return 0, [], "the steps have no new names: " + err
    orig = open(path, "rb").read()
    edits = [{"start": t["start"], "end": t["end"], "theorem": t["theorem"], "text": t["text"].encode()} for t in j["theorems"] if t["changed"]]
    kept = {e["theorem"] for e in batch.apply_batch(locate(path)[1], path, edits)} if edits else set()
    if kept:
        new, err = census(path, opts)
        if new is None or new["statements"] != statements:
            open(path, "wb").write(orig)
            return 0, [e["theorem"] for e in edits], "the steps keep their names: " + (err or "a statement changed")
    named = sum(bool(s["new"]) for t in j["theorems"] if t["theorem"] in kept for s in t["steps"])
    return named, [e["theorem"] for e in edits if e["theorem"] not in kept], ""


def one(path, check, opts, names="new"):
    """The report of one file."""
    c0, err = census(path, opts)
    if c0 is None:
        return {"path": path, "error": err}
    rep = {"path": path, "total": c0["total"], "before": len(c0["bad"]), "left": dict(c0["bad"])}
    if check:
        return rep
    orig, c = open(path, "rb").read(), c0
    _, mod = locate(path)
    for _ in range(ROUNDS if c0["bad"] else 0):
        src = open(path, "rb").read()
        why = {}
        edits = []
        for t in rewrite(path, sorted(c["bad"]), opts):
            if t.get("ok"):
                edits.append(edit_of(src, t))
            else:
                why[t["theorem"]] = (t.get("why") or "").strip()
        edits = [e for e in edits if src[e["start"]:e["end"]] != e["text"]]
        kept = {e["theorem"] for e in batch.apply_batch(mod, path, edits)}
        for e in edits:
            if e["theorem"] not in kept:
                why[e["theorem"]] = "the file does not compile with the new proof: " + e.get("error", "")
        new, err = census(path, opts) if kept else (c, "")
        if new is None or new["statements"] != c0["statements"]:
            open(path, "wb").write(orig)
            rep["error"] = "put back as it was: " + (err or "a statement changed")
            return rep
        progress = len(new["bad"]) < len(c["bad"])
        c = new
        rep["left"] = {n: w + (f"; the tool: {why[n]}" if why.get(n) else "") for n, w in c["bad"].items()}
        if not c["bad"] or not progress:
            break
    if names != "no":
        rep["named"], rep["unnamed"], err = name_steps(path, names, c0["statements"], opts)
        if err:
            rep["error"] = err
    return rep


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--names", choices=["new", "all", "no"], default="new")
    ap.add_argument("--exclude", action="append", default=[])
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--log")
    a, rest = ap.parse_known_args()
    opts = [o for o in rest if o.startswith("-D")]
    if len(opts) != len(rest):
        ap.error(f"unknown arguments: {rest}")
    if not os.path.exists(EXE):
        sys.exit("run this from the root of paclib, after `lake build paclib`")
    opts = opts or ["-DautoImplicit=false"]  # as in lakefile.toml
    work.lean_args = lambda mod: opts
    files = lean_files(a.paths, a.exclude)
    reps = []
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(lambda p: one(p, a.check, opts, a.names), files):
            reps.append(r)
            if r.get("error"):
                print(f"{r['path']}: {r['error']}", flush=True)
            elif r["before"]:
                done = r["before"] - len(r["left"])
                print(r["path"] + ("" if a.check else f": {done} of {r['before']} proofs put into H-form"), flush=True)
            if r.get("named"):
                print(f"{r['path']}: {r['named']} steps named", flush=True)
            for n in r.get("unnamed", []):
                print(f"  the steps keep their names, because the file does not compile with the new ones: {n}", flush=True)
            for n, w in r.get("left", {}).items():
                print(f"  not in H-form: {n}: {' '.join(w.split())[:300]}", flush=True)
    if a.log:
        json.dump(reps, open(a.log, "w"), indent=1, ensure_ascii=False)
    total, left = sum(r.get("total", 0) for r in reps), sum(len(r.get("left", {})) for r in reps)
    errors = sum("error" in r for r in reps)
    print(f"{total - left} of {total} proofs in H-form, in {len(files)} files"
          + (f"; {errors} files with an error" if errors else ""))
    sys.exit(1 if left or errors else 0)


if __name__ == "__main__":
    main()
