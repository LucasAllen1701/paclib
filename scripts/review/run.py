#!/usr/bin/env python3
"""Check what a pull request adds to paclib, and list what a person should look at (docs/review-check.md).

Compares the library in the working tree with the one at another commit, from the builds of both, and checks each theorem that is
new or whose statement changed.

It stops a pull request (exit code 1) if
* `exact?` proves a new theorem from Mathlib alone (the exact? rule, SPEC §9.1);
* a new theorem states the same as another theorem of the library, up to renaming variables and reordering hypotheses;
* two files have a theorem with the same name (Lean imports both without an error if the statements agree);
* anything in the library uses `sorry` or an axiom that is not one of Lean's three;
* a module is in a folder that lakefile.toml does not list, so that nothing would build it.

It lists, for a person to judge,
* new definitions, and definitions or statements that changed or are gone;
* new theorems that are a case of another theorem of the library, and older ones that are a case of a new one;
* new theorems whose proof rests on a single theorem of Mathlib: if they are a case of it, they stay out (SPEC §9.1);
* new theorems with a hypothesis or variable that their proof does not use;
* new theorems on which `exact?` ran out of time, which counts as not proved;
* new theorems that do not have the name that the naming tool gives them. The person who opens the pull request adds the reason.

The report is Markdown, to go at the top of the pull request. CI writes the same report to the page of its run.

Usage, from the root of paclib, after `lake exe cache get`:
  python3 scripts/review/run.py [--base REF] [--quick] [--jobs N] [--out REPORT.md] [--log LOG.json]
  --base    the commit to compare with: where this branch left REF (default origin/main)
  --quick   leave out `exact?`, which takes most of the time (about 10 seconds of one core for each new theorem)
"""
import argparse, collections, concurrent.futures, json, os, pathlib, re, subprocess, sys, tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
WORK = ROOT / ".lake/review"
EXE = ROOT / ".lake/build/bin/paclib"
# `exact?` finds these when two sides are the same by definition. For a link between a definition of Mathlib and one of paclib
# (SPEC §9.2) that is as it should be.
BY_DEFINITION = ("Eq.to_iff", "Iff.of_eq", "Iff.rfl", "Iff.refl", "iff_of_eq", "rfl", "Eq.refl")
# Lemmas about equality that tactics leave in a proof. They do not count as the theorem that a proof rests on.
PLUMBING = ("congrFun'", "congrFun", "congrArg", "congr", "id_eq", "of_eq_true", "eq_self", "iff_self", "Nat.cast_one", "Nat.cast_zero")
LIBS = ("Definitions", "Lemmas")  # the first is only in versions before 2026-12-27


def sh(*cmd, cwd=ROOT, **kw):
    return subprocess.run(cmd, cwd=cwd, check=True, text=True, **kw)


def build(*targets, cwd=ROOT):
    """`lake build`, which shows its output only if it fails: it repeats every warning of the library."""
    r = subprocess.run(["lake", "build", *targets], cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        sys.exit(r.stdout + f"\n`lake build {' '.join(targets)}` failed in {cwd}")


def out(*cmd, cwd=ROOT):
    return sh(*cmd, cwd=cwd, stdout=subprocess.PIPE).stdout.strip()


def modules(root):
    """The build targets of the library, their modules, and the files with mathematics that are in none of them."""
    lake = tomllib.load(open(root / "lakefile.toml", "rb"))
    libs = [l for l in lake["lean_lib"] if l["name"] in LIBS]
    files = {".".join(f.relative_to(root).with_suffix("").parts) for f in (root / "Paclib").rglob("*.lean")}
    maths = {m for m in files if m not in ("Paclib.Basic", "Paclib.Tactic") and not m.startswith("Paclib.Tactic.")}
    built = {m for l in libs for m in l.get("roots", [])}
    built |= {m for l in libs for g in l.get("globs", []) for m in maths if m.startswith(g.removesuffix("+"))}
    return [l["name"] for l in libs], sorted(built), sorted(maths - built)


def lean_env(root):
    """The environment in which the tool reads the build in `root`."""
    env = dict(os.environ)
    here = str(ROOT / ".lake/build/lib/lean")
    env["LEAN_PATH"] = out("lake", "env", "printenv", "LEAN_PATH").replace(here, str(root / ".lake/build/lib/lean"))
    return env


def decls(root, mods, name):
    f = WORK / f"{name}.jsonl"
    sh(str(EXE), "decls", "--out", str(f), *mods, cwd=root, env=lean_env(root))
    return [json.loads(l) for l in open(f)]


def checkout(ref):
    """The library at `ref`, built beside this one with the same Mathlib. None if it is on another Lean or Mathlib."""
    commit = out("git", "merge-base", ref, "HEAD")
    for f in ("lean-toolchain", "lake-manifest.json"):
        if out("git", "show", f"{commit}:{f}") != (ROOT / f).read_text().strip():
            return commit, None
    base = ROOT / ".lake/review-base"
    if base.exists():
        sh("git", "checkout", "-q", "--detach", commit, cwd=base)
    else:
        sh("git", "worktree", "prune")
        sh("git", "worktree", "add", "-q", "--detach", str(base), commit)
    (base / ".lake").mkdir(exist_ok=True)
    if not (base / ".lake/packages").exists():
        (base / ".lake/packages").symlink_to(ROOT / ".lake/packages")
    build(*modules(base)[0], cwd=base)
    return commit, base


def search(todo, news, mods, jobs, size=60):
    """Run `paclib review` on the pairs (scope, theorem) in `todo`. {pair: result}

    Each process gets at most `size` of them, because its memory grows with their number. The pairs left over because a process
    died are run again, one process at a time."""
    found = {}
    (WORK / "new").write_text("".join(n + "\n" for n in news))
    env = lean_env(ROOT)

    def run(k, part):
        t, o = WORK / f"todo.{k}", WORK / f"found.{k}.jsonl"
        t.write_text("".join(f"{s} {n}\n" for s, n in part))
        o.write_text("")
        subprocess.run([str(EXE), "review", "--out", str(o), "--todo", str(t), "--new", str(WORK / "new"), *mods], cwd=ROOT, env=env)
        return [json.loads(l) for l in open(o) if l.endswith("\n")]

    for workers in (jobs, 1):
        rest = [t for t in todo if t not in found]
        n = max(min(workers, len(rest)), -(-len(rest) // size))
        parts = [rest[i::n] for i in range(n)]
        with concurrent.futures.ThreadPoolExecutor(workers) as pool:
            for rs in pool.map(run, range(n), parts):
                found.update({(r["scope"], r["name"]): r for r in rs})
    return found


def signature(d, flat=True):
    """The declaration as its file has it, up to the `:=` before its proof or value. `flat` puts it on one line."""
    f = ROOT / (d["module"].replace(".", "/") + ".lean")
    text = "".join(open(f).readlines()[d["line"] - 1:])
    text = re.sub(r"\A(\s*(/--.*?-/|@\[[^\]]*\]))+", "", text, flags=re.S)
    depth = lets = 0
    for m in re.finditer(r"[(\[{⦃⟨]|[)\]}⦄⟩]|\blet\b|:=|\bwhere\b|\n\n", text):
        t = m.group()
        if t in "([{⦃⟨":
            depth += 1
        elif t in ")]}⦄⟩":
            depth -= 1
        elif t == "let":
            lets += 1
        elif t == ":=" and lets and depth == 0:
            lets -= 1
        elif depth == 0 or t == "\n\n":
            text = text[:m.start()]
            break
    return " ".join(text.split()) if flat else text.strip()


def short(n):
    return re.sub(r"^Paclib\.", "", n)


def code(s, limit=400):
    s = " ".join(s.split())
    s = s if len(s) <= limit else s[:limit] + " …"
    return "`` " + s + " ``" if "`" in s else f"`{s}`"


def compare(old, new):
    """What is new, changed, moved and gone."""
    by_name = {d["name"]: d for d in old}
    now = {d["name"] for d in new}
    keys = collections.defaultdict(list)
    for d in old:
        keys[d["key"]].append(d["name"])
    c = {"new": [], "changed": [], "renamed": [], "gone": []}
    for d in new:
        if d["name"] in by_name:
            # `form` also sees whether a variable is explicit, which matters to whoever uses the lemma
            if any(by_name[d["name"]][k] != d[k] for k in ("key", "form")):
                c["changed"].append(d)
        else:
            was = [n for n in keys[d["key"]] if n not in now]
            if was:
                keys[d["key"]].remove(was[0])
                c["renamed"].append((was[0], d))
            else:
                c["new"].append(d)
    moved = {n for n, _ in c["renamed"]}
    c["gone"] = [d for d in old if d["name"] not in now and d["name"] not in moved]
    return c


def report(c, new, found, missing, quick):
    stop, look, links = [], [], []
    check = c["new"] + c["changed"]
    names = {d["name"] for d in check}
    mine = {d["name"] for d in new}
    keys = collections.defaultdict(list)
    for d in new:
        keys[d["key"]].append(d)
    for m in missing:
        stop.append((m, "is in a folder that lakefile.toml does not list, so nothing builds it", None))
    homes = collections.defaultdict(list)
    for d in new:
        homes[d["name"]].append(d["module"])
    for n, ms in homes.items():
        if len(ms) > 1:  # Lean says nothing about it when the statements agree
            stop.append((n, "is in more than one file: " + ", ".join(code(m) for m in ms), None))
    for d in new:  # all of them, because a proof can change when its statement does not
        if d["axioms"]:
            sorry = "sorryAx" in d["axioms"]
            stop.append((d["name"], "uses `sorry`" if sorry else "uses the axioms " + ", ".join(d["axioms"]), d))
    for d in check:
        n = d["name"]
        if d["kind"] != "theorem":
            kind = "definition" if d["kind"] == "def" else d["kind"]
            look.append((n, f"a new {kind}, named by hand" if d in c["new"] else f"was here before, and the {kind} changed", d))
            continue
        if d in c["changed"]:
            look.append((n, "was here before, and its statement changed", d))
        same = [e["name"] for e in keys[d["key"]] if e["name"] != n and e["kind"] == "theorem"]
        if same and not (same[0] in names and same[0] > n):  # of two new ones, one is enough
            stop.append((n, f"states the same as {code(short(same[0]))}", d))
        if not quick:
            r = found.get(("mathlib", n))
            if r is None:
                stop.append((n, "was not checked: `exact?` ran out of memory", d))
            elif r["result"] == "proved" and d["own"] and r["theorem"] in BY_DEFINITION:
                links.append(n)
            elif r["result"] == "proved":
                stop.append((n, f"is proved by `exact?`: {code(r['proof'])}", d))
            elif r["result"] == "timeout":
                look.append((n, "`exact?` ran out of time", d))
        r = found.get(("paclib", n))
        if r is None:
            stop.append((n, "was not compared with the rest of the library, because the check ran out of memory", d))
        elif r["result"] == "proved" and r["theorem"] not in same:
            look.append((n, f"is a case of {code(short(r['theorem']))}: {code(r['proof'])}", d))
        uses = [u for u in d["uses"] if u not in PLUMBING]
        if len(uses) == 1 and uses[0] not in mine:
            look.append((n, f"its proof rests on one theorem of Mathlib, {code(uses[0])}: is it a case of that?", d))
        if d["unused"]:
            k = len(d["unused"])
            look.append((n, f"its proof does not use {'one' if k == 1 else k} of its hypotheses or variables", d))
    for d in new:
        r = found.get(("new", d["name"]))
        if r and r["result"] == "proved" and r["theorem"] not in [e["name"] for e in keys[d["key"]]]:
            look.append((d["name"], f"was here before, and is now a case of the new {code(short(r['theorem']))}: {code(r['proof'])}", d))
    for d in c["gone"]:
        look.append((d["name"], "is gone, or its name and statement both changed", None))
    stopped = {n for n, _, _ in stop}
    look = [x for x in look if x[0] not in stopped]  # first things first: the rest shows once these are fixed

    def table(rows):
        by = collections.OrderedDict()
        for n, why, d in rows:
            by.setdefault(n, (d, []))[1].append(why)
        ls = []
        for n, (d, whys) in by.items():
            ls.append(f"- **`{short(n)}`** " + "; ".join(whys) + (f"  \n  {code(signature(d))}" if d else ""))
        return ls

    thms = [d for d in check if d["kind"] == "theorem"]
    seen = {n for n, _, _ in look}
    n_look, n_stop = len(seen), len(stopped)
    md = []
    if stop:
        md += [f"### To fix first: {n_stop}", ""] + table(stop) + [""]
    md += [f"### For you to judge: {n_look}", ""] + (table(look) or ["Nothing."]) + [""]
    rest = [d for d in thms if d["name"] not in seen and d["name"] not in stopped]
    if rest:
        how = "They are not a case of another lemma of paclib" + ("." if quick else ", and `exact?` does not prove them from Mathlib.")
        md += [f"### Passed every check: {len(rest)} of the {len(thms)} new or changed lemmas", "", how, "",
               "<details><summary>The list</summary>", ""]
        md += [f"- `{short(d['name'])}`  \n  {code(signature(d))}" for d in rest] + ["", "</details>", ""]
    by_hand = [d for d in c["new"] if d["kind"] == "theorem" and d["name"] != d["suggested"]]
    if by_hand:
        n_new = sum(d["kind"] == "theorem" for d in c["new"])
        md += [f"### Named by hand: {len(by_hand)} of {n_new} new lemma{'' if n_new == 1 else 's'}", "",
               "The naming tool has another name for these. Write the reason next to each one, and add the count to the table in docs/naming.md.", ""]
        rows = [f"- `{short(d['name'])}`: the tool says " + (code(short(d["suggested"])) if d["suggested"] else "nothing") + ". Reason: "
                for d in by_hand]
        md += (rows if len(rows) <= 10 else ["<details><summary>The list</summary>", ""] + rows + ["", "</details>"]) + [""]
    if links:
        md += ["`exact?` proves these too, but they link a definition of paclib to another one and hold by definition: "
               + ", ".join(f"`{short(n)}`" for n in links) + ".", ""]
    if c["renamed"]:
        md += [f"Renamed, with the same statement: " + ", ".join(f"`{short(a)}` to `{short(d['name'])}`" for a, d in c["renamed"]) + ".", ""]
    if quick:
        md += ["This was a quick run, without `exact?`.", ""]
    return "\n".join(md), bool(stop)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--jobs", type=int, default=min(3, os.cpu_count() or 1),
                    help="processes for the search, about 4 GB each (default 3)")
    ap.add_argument("--out", type=pathlib.Path)
    ap.add_argument("--log", type=pathlib.Path)
    a = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    libs, mods, missing = modules(ROOT)
    build("paclib", *libs)
    new = decls(ROOT, mods, "new-decls")
    commit, base = checkout(a.base)
    if base:
        old = decls(base, modules(base)[1], "old-decls")
    else:
        old = []
        print("The other commit has another Lean or Mathlib, so every theorem is checked.", file=sys.stderr)
    c = compare(old, new)
    thms = [d["name"] for d in c["new"] + c["changed"] if d["kind"] == "theorem"]
    before = [d["name"] for d in new if d["kind"] == "theorem" and d["name"] not in set(thms)]
    todo = [("paclib", n) for n in thms]
    if thms:
        todo += [("new", n) for n in before]
    if not a.quick:
        todo += [("mathlib", n) for n in thms]
    print(f"Compared with {commit[:7]}: {len(c['new'])} new, {len(c['changed'])} changed, {len(c['renamed'])} renamed, "
          f"{len(c['gone'])} gone.", file=sys.stderr, flush=True)
    found = search(todo, thms, mods, a.jobs) if todo else {}
    md, stop = report(c, new, found, missing, a.quick)
    (a.out.write_text(md) if a.out else print(md))
    if a.log:
        a.log.write_text(json.dumps(list(found.values()), indent=1, ensure_ascii=False) + "\n")
    sys.exit(1 if stop else 0)


if __name__ == "__main__":
    main()
