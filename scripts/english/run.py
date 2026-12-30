#!/usr/bin/env python3
"""Put paclib, or a part of it, in English (docs/english.md).

usage: run.py [--out FILE.md] [--json FILE.jsonl] [--statements] [--jobs J] [WHAT ...]
       run.py --check-phrases

WHAT is a Lean file, a folder, or the name of a declaration such as `Paclib.Nat.two_mul_sum_Icc_one_id` (`Paclib.` can be left out). Without it, all
of paclib. The result is a text in Markdown, with the Lean and the English of each declaration. For a theorem that is its statement, its proof
and what each lemma in the proof says. `--statements` leaves the proofs out, which is much faster. `--json` keeps what Lean wrote.

No language model has a part in this. Lean reads the file, and `Paclib/Tactic/English/phrases.txt` says what each definition is called. A
definition without a phrase stays in Lean. `--check-phrases` looks for phrases of definitions that Lean does not know.

Build first: `lake build Lemmas paclib`.

  python3 scripts/english/run.py --out /tmp/swap.md Paclib/Data/Finset/Image.lean
"""
import argparse, collections, concurrent.futures, importlib.util, json, os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE)]
import text

spec = importlib.util.spec_from_file_location("review", ROOT / "scripts/review/run.py")
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)

EXE = ROOT / ".lake/build/bin/paclib"
PHRASES = ROOT / "Paclib/Tactic/English/phrases.txt"


def english(args, out, env):
    """Run the tool. What it wrote, or its message if it failed."""
    r = subprocess.run([str(EXE), "english", "--phrases", str(PHRASES), "--out", str(out), *args], cwd=ROOT, env=env, capture_output=True, text=True)
    if r.returncode:
        return [], r.stderr.strip()[-400:] or f"exit code {r.returncode}"
    return [json.loads(l) for l in open(out)], ""


def statements(mods, env):
    with tempfile.TemporaryDirectory() as tmp:
        rows, err = english(mods, f"{tmp}/s.jsonl", env)
    if err:
        sys.exit(err)
    return rows


def proofs(mods, env, jobs):
    """The theorems of the modules `mods` with their proofs. {name: row}, and what went wrong"""
    found, bad = {}, []
    with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        runs = ex.map(lambda k: english(["--proofs", mods[k], "-DautoImplicit=false"], f"{tmp}/{k}.jsonl", env), range(len(mods)))
        for m, (rows, err) in zip(mods, runs):
            if err or rows[-1]["errors"]:
                bad.append(f"{m}: {err or str(rows[-1]['errors']) + ' errors in Lean'}")
            found.update({r["name"]: r for r in rows if "name" in r})
    return found, bad


def targets(what, mods):
    """The modules that are asked for as a whole, the names, and the modules that may have them."""
    if not what:
        return set(mods), set(), set()
    out, names, where = [], set(), []
    for w in what:
        p = pathlib.Path(w)
        if p.exists():
            files = [p] if p.is_file() else sorted(p.rglob("*.lean"))
            out += [".".join(f.resolve().relative_to(ROOT).with_suffix("").parts) for f in files]
            continue
        short = w.removeprefix("Paclib.")
        last = re.escape(short.split(".")[-1])
        hits = [m for m in mods if re.search(rf"\b(theorem|lemma|def|structure|inductive|class|abbrev|instance) (\S+\.)?{last}(?![\w.'])", (ROOT / (m.replace(".", "/") + ".lean")).read_text())]
        if not hits:
            sys.exit(f"there is no file, folder or declaration `{w}`")
        where += hits
        names.add("Paclib." + short)
    return set(out) & set(mods), names, set(where)


def markdown(r, lean):
    """The section of one declaration."""
    out = [f"## {review.short(r['name'])}", ""]
    if lean:
        out += ["```lean", lean.rstrip(), "```", ""]
    if "error" in r:
        return out + [f"There is no English for this: {r['error']}", ""]
    out += text.text_md(r["text"])
    if r.get("proof"):
        out += ["**Proof.**", ""] + text.blocks_md(r["proof"])
        if r["uses"]:
            out += ["**What the lemmas say.**", ""]
            out += [f"- `{u['name']}`: " + (" ".join(text.markdown(p) for p in u["text"]["paras"]) if "text" in u else "") for u in r["uses"]] + [""]
    return out


def source(module, line):
    """The declaration that starts at `line`, up to the next blank line outside of brackets."""
    ls = (ROOT / (module.replace(".", "/") + ".lean")).read_text().split("\n")
    a = line - 1
    if ls[a].startswith("/--"):  # `line` is that of the docstring for a definition
        while "-/" not in ls[a]:
            a += 1
        a += 1
    while a > 0 and not re.match(r"@\[|(private |protected |noncomputable )*(theorem|lemma|def|structure|inductive|class|abbrev|instance)\b", ls[a]):
        a -= 1
    b = a
    while b < len(ls) and (ls[b].strip() or b == a):
        b += 1
    return "\n".join(ls[a:b])


def strangers(r):
    """The numbers of facts that a proof refers to and that no fact has."""
    texts = [" ".join(r["text"]["paras"])]

    def walk(bs):
        for b in bs:
            texts.extend(b[k] for k in ("claim", "p", "lead") if k in b)
            texts.extend(l[2] for l in b.get("chain", []))
            walk(b.get("proof", []))
            for i in b.get("list", []):
                walk(i)
    walk(r.get("proof", []))
    # "by (1) and theorem `a`", "follows from induction and (1)"
    called = {n for t in texts for s in re.findall(r"\b(?:[Bb]y|from|This proves|contradicts) (?:(?:the )?induction(?: hypothesis)?(?:, | and ))?((?:\(\d+\)(?:, | and )?)+)", t) for n in re.findall(r"\d+", s)}
    every = [n for t in texts for n in re.findall(r"\((\d+)\)", re.sub(r"\b(?:[Bb]y|from|This proves|contradicts) (?:(?:the )?induction(?: hypothesis)?(?:, | and ))?(?:\(\d+\)(?:, | and )?)+|\$[^$]*\$", "", t))]
    return sorted(called - set(every)) + sorted({n for n in every if every.count(n) > 1})


def summary(rows):
    """How much of it is in English."""
    miss = collections.Counter()
    lean = collections.Counter()
    for r in rows:
        for n, k in r.get("missing", []):
            miss[n] += k
        lean.update(r.get("inLean", []))
    ps = [r for r in rows if "proof" in r]
    out = [f"{len(rows)} declarations, {len(ps)} of them with a proof in English"]
    out += [f"  no English for {r['name']}: {r['error']}" for r in rows if "error" in r]
    for what, c in (("definitions without a phrase", miss), ("tactics that stay in Lean", lean)):
        if c:
            out.append(f"  {what}: " + ", ".join(f"{n} ({k})" for n, k in c.most_common(12)) + (f" and {len(c) - 12} more" if len(c) > 12 else ""))
    if ns := [f"{r['name']} ({', '.join(s)})" for r in ps if (s := strangers(r))]:
        out.append(f"  numbers of facts that are missing or there twice: {'; '.join(ns)}")
    if n := sum(r.get("failed", 0) for r in rows):
        out.append(f"  places in proofs that the tool could not read: {n}")
    return "\n".join(out)


def read(what=(), proofs_too=True, jobs=os.cpu_count() or 1):
    """The rows for the declarations `what`, in the order of the files, and what went wrong."""
    env = review.lean_env(ROOT)
    mods, names, where = targets(what, review.modules(ROOT)[1])
    rows = [r for r in statements(sorted(mods | where), env) if r["module"] in mods or r["name"] in names]
    if not proofs_too:
        return rows, []
    found, bad = proofs(sorted({r["module"] for r in rows}), env, jobs)
    return [{**r, **found.get(r["name"], {})} for r in rows], bad


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", nargs="*")
    ap.add_argument("--out", type=pathlib.Path)
    ap.add_argument("--json", type=pathlib.Path)
    ap.add_argument("--statements", action="store_true")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--check-phrases", action="store_true")
    a = ap.parse_args()
    if not EXE.exists():
        sys.exit("build first: lake build Lemmas paclib")
    if a.check_phrases:
        r = subprocess.run([str(EXE), "english", "--phrases", str(PHRASES), "--check", *review.modules(ROOT)[1]], cwd=ROOT, env=review.lean_env(ROOT), text=True)
        sys.exit(r.returncode)
    rows, bad = read(a.what, not a.statements, a.jobs)
    if a.json:
        a.json.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows))
    if a.out:
        a.out.write_text("\n".join(l for r in rows for l in markdown(r, source(r["module"], r["line"]))))
    print(summary(rows))
    for b in bad:
        print("  " + b)
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
