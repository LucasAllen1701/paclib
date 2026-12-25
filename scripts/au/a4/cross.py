#!/usr/bin/env python3
"""A4: shared lemmas across files, named by the naming tool and placed by SPEC §9.1 (docs/A4.md).

The files of the run (scripts/au/a4/files.txt, in import order) start from their H-form inputs
(.lake/a4/in, made by scripts/au/a4/hform.sh). Then:

1. `paclib same --all` lists, for each file, every statement (theorems, and H-form steps lifted to
   closed statements), with a key that is the same in every file for statements that are the same
   up to renaming (Paclib/Tactic/AU/Same.lean).
2. Statements with the same key are one group, whichever files they are in. A group needs two
   members, in one file or in several.
3. Each group gets a name: the naming tool's first suggestion that no constant has and no file of
   the corpus uses (`same.choose_name`).
4. Each group's lemma is placed by the rule settled on 2026-12-25 (SPEC §9.1): after everything its
   statement and proof use, before everything that uses it, at the earliest place that fits, with
   the shortest proof that works there. When a member is already a theorem, the earliest such
   theorem is the lemma (it is not moved). Otherwise the places tried are, earliest first:
   a. **the library**, when the statement mentions only Mathlib and Lean (no constant of the
      corpus): a paclib module named after the last Mathlib module the statement needs
      (`Mathlib.A.B` gives `Paclib.A.B`), under `namespace Paclib`. These modules are staged in
      .lake/a4/lib (copies in scripts/au/a4/library), not added to paclib itself;
   b. **after the last definition the statement mentions**, in the file of the run that has it;
   c. **before the first member**, in the earliest file with a member (A3's place), when every
      other member's file imports that file.
   At each place, the members' own proofs are tried shortest first, each with the namespaces of the
   member's declaration and its `open`s opened (`open … in`), then with fewer (up to six texts). A proof that mentions a constant the place
   does not have yet is not tried there.
5. The files are rewritten in import order: each gets the lemmas placed in it and the calls of
   its members (as in A3: `have s : T := @L …`, `exact @L …`, with fallbacks), and is compiled
   (`batch.apply_batch`). A lemma that compiles nowhere in its file moves to its next place. The
   rewritten file is compiled to its .olean, so that the next files see its lemmas; the original
   .olean files are put back at the end.
6. A new lemma is kept when at least two members call it, an existing theorem when at least one
   does. If one is not, the run is made again without it.
7. The gate, for every file: it compiles, every original theorem keeps its statement, and no
   theorem leaves H-form. Each staged library module compiles.

usage: cross.py [MODULE…] [--fresh]   (default: the files of scripts/au/a4/files.txt)
Writes data/a4/cross.json (every group, with its name, place, proof and calls), data/a4/gate.json,
scripts/au/a4/edits/MODULE.patch (from the H-form input) and scripts/au/a4/library/.
"""
import argparse, difflib, functools, glob, importlib.util, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, "..", "..", "e1"), os.path.join(HERE, "..", "..", "c1"),
                os.path.join(HERE, "..", "..", "m1c")]
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402
import imports as impgraph  # noqa: E402

_spec = importlib.util.spec_from_file_location("au_same", os.path.join(HERE, "..", "same.py"))
S = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(S)
L = S.L

ROOT = hoist.ROOT            # working copies, .lake/e1/src
IN = ".lake/a4/in"           # H-form inputs
DATA = "data/a4"
EDITS = "scripts/au/a4/edits"
LIB = ".lake/a4/lib"         # staged library modules, with their .olean files
KEEP = "scripts/au/a4/library"
OLEAN = ".lake/build/lib/lean"
BACKUP = ".lake/a4/olean-orig"
CORPUS = ".lake/corpora/analysis"
STAGE = "PaclibA4"           # the staged library modules' root (scripts/au/a4/library has them as Paclib)
DOC = "/-- Found by the antiunifier (A4: the same statement up to renaming{where}). -/\n"


def run_order(mods):
    if mods:
        return mods
    return [l.split()[1] for l in open("scripts/au/a4/files.txt") if l.strip() and not l.startswith("#")]


def is_corpus(mod):
    p = impgraph.source(mod)
    return p is not None and p.startswith(".lake/corpora/")


@functools.lru_cache(maxsize=None)
def closure(mod):
    return frozenset(impgraph.closure([mod]))


# ---------------------------------------------------------------- step 1: the statements

def run_same(mod, fresh):
    out = f"{DATA}/same/{mod}.json"
    inp = os.path.join(IN, work.rel(mod))
    if not fresh and os.path.exists(out) and os.path.getmtime(out) > os.path.getmtime(inp):
        return json.load(open(out))
    os.makedirs(os.path.dirname(out), exist_ok=True)
    env = dict(os.environ, PACLIB_SOURCE_ROOT=IN)
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "same", "--all", "--out", out]
                       + work.lean_args(mod) + [mod], env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"same failed on {mod}:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return json.load(open(out))


# ---------------------------------------------------------------- step 2: groups across files

def join(order, reps, files):
    groups = {}
    for mod in order:
        for g in reps[mod]["groups"]:
            G = groups.setdefault(g["key"], dict(key=g["key"], info=g, infos={}, members=[]))
            G["infos"][mod] = g
            for m in g["members"]:
                m = dict(m, mod=mod)
                G["members"].append(m)
    out = []
    for G in groups.values():
        if len(G["members"]) < 2:
            continue
        G["members"].sort(key=lambda m: (order.index(m["mod"]), S.pos(reps[m["mod"]], files[m["mod"]], m)))
        G["files"] = sorted({m["mod"] for m in G["members"]}, key=order.index)
        # a name is taken when it is taken in any member's file
        names = {}
        for g in G["infos"].values():
            for c in g.get("names") or []:
                d = names.setdefault(c["name"], dict(c))
                d["taken"] = d.get("taken") or c.get("taken")
                d["same"] = d.get("same") or c.get("same")
        G["info"] = dict(G["info"], names=list(names.values()))
        # the module of each constant of the statement ("" in a file's own list is that file)
        cm = {}
        for mod, g in G["infos"].items():
            for c, m in g.get("consts") or []:
                cm[c] = m or mod
        G["cmods"] = cm
        out.append(G)
    return out


# ---------------------------------------------------------------- step 3, 4: names and places

def corpus_words():
    """Every identifier of the corpus, whole and by its last component."""
    words = set()
    for p in glob.glob(f"{CORPUS}/**/*.lean", recursive=True):
        for w in re.findall(r"[A-Za-z_][\w'!?.]*", open(p, encoding="utf-8").read()):
            words.add(w)
            words.add(w.split(".")[-1])
    return words


def latest(mods):
    """The module among mods that imports the most of the others (the place after which all of
    them are available)."""
    mods = [m for m in mods if m]
    best = None
    for m in mods:
        c = closure(m)
        score = (sum(1 for x in mods if x in c), len(c))
        if best is None or score > best[0]:
            best = (score, m)
    return best[1] if best else None


def mirror(mod):
    """The library module for a lemma that comes after module `mod`: Mathlib.A.B gives Paclib.A.B.
    While staged, it is `PaclibA4.A.B` (Lean looks for every `Paclib.…` module in the one folder
    that has paclib's own), and its copy in scripts/au/a4/library is at Paclib/A/B.lean."""
    if mod.startswith("Mathlib."):
        return STAGE + "." + mod[len("Mathlib."):]
    return STAGE + "." + mod


def namespace_at(f, ln):
    """The namespace open at line ln (0-based) of the file."""
    stack = []
    for line in f.lines[:ln]:
        m = re.match(r"\s*(namespace|section|noncomputable\s+section)\b\s*([\w.'«»]*)", line)
        if m:
            stack.append((m.group(1) == "namespace", m.group(2)))
        elif re.match(r"\s*end\b", line) and stack:
            stack.pop()
    return ".".join(n for isns, n in stack if isns and n)


def opens_for(m, here_ns):
    """`open … in` for a member's proof away from its own place: its namespace (each prefix) and
    its `open`s."""
    # the namespaces a proof inside the declaration sees: those of its full name (`theorem
    # ENNReal.foo` opens `ENNReal` in its proof), which include the namespace it was declared in
    parts = m["decl"].split(".")[:-1]
    xs = [".".join(parts[:i + 1]) for i in range(len(parts))]
    xs = [x for x in xs if x != here_ns]
    xs += [o for o in m.get("opens") or [] if o not in xs]
    return xs


def proofs_of(G, files):
    """The step members' proofs, shortest first: (length, text, intro names, member)."""
    out = []
    g = G["info"]
    for m in G["members"]:
        if m["kind"] != "step":
            continue
        f = files[m["mod"]]
        sp = S.member_span(REPS[m["mod"]], f, m)
        if not sp:
            continue
        t = S.proof_text(f, *sp)
        if t is None:
            continue
        names = [a["name"] or g["binders"][i] for i, a in enumerate(m["args"])]
        extra = "".join(f"  have {a} := {b}\n" for a, b in (x for x in m["merged"] if x) if a not in names)
        out.append((len(t), extra + t, names, m))
    out.sort(key=lambda x: x[0])
    return out


def lemma_text(G, name, stmt, proof, names, opens, omit, where):
    intro = ("  intro " + " ".join(names) + "\n") if names else ""
    o = f"omit {' '.join(omit)} in\n" if omit else ""
    op = f"open {' '.join(opens)} in\n" if opens else ""
    return (f"{o}{op}" + DOC.format(where=where) + f"theorem {name} : {stmt} := by\n{intro}{proof}\n\n").encode()


def place(G, order, files, reps, lib_ok=True):
    """The places to try for a new lemma, earliest first: a list of (kind, module, byte offset or
    None, [lemma texts]), and the reason when there is none."""
    g = G["info"]
    mf = G["files"]
    nfiles = len(mf)
    where = f", in {nfiles} files" if nfiles > 1 else ""
    run = set(order)
    smods = {m for m in G["cmods"].values()}
    run_mods = [m for m in smods if m in run]
    corpus_mods = [m for m in smods if m not in run and is_corpus(m)]
    proofs = proofs_of(G, files)
    if not proofs:
        return [], "no proof text found"
    stmt_root = g.get("sourceRoot") or g.get("source")
    if not stmt_root:
        return [], "statement does not print back"
    places = []
    # a. the library
    if lib_ok and not run_mods and not corpus_mods:
        home = latest([m for m in smods if not m.startswith("Init.Prelude")]) or "Init.Prelude"
        libmod = mirror(home)
        texts, needs = [], []
        for _, t, names, m in proofs:
            if m["proofOwn"] or any(is_corpus(x) for x in m["proofMods"]):
                continue
            for ops in (opens_for(m, ""), list(m.get("opens") or []), []):
                txt = lemma_text(G, G["name"], stmt_root, t, names, ops, [], where)
                if txt not in texts:
                    texts.append(txt)
                    needs.append(sorted(set(m["proofMods"]) | smods))
            if len(texts) >= 6:
                break
        if texts:
            places.append(dict(kind="library", mod=libmod, at=None, texts=texts, needs=needs, home=home))
    # b. after the last definition the statement mentions, in the run's file that has it
    if run_mods:
        E = max(run_mods, key=order.index)
        dl = reps[E]["declLines"]
        ends = []
        for c, m in G["cmods"].items():
            if m != E:
                continue
            d = c
            while d and d not in dl:
                d = d.rpartition(".")[0]
            if d:
                ends.append(dl[d][1])
        if ends and all(E == x or E in closure(x) for x in mf):
            fE = files[E]
            ln = max(ends)  # 1-based end line of the last definition: insert after it
            # the first member in E, if any, must come after the place
            first_in_E = [L.decl_lines(reps[E], fE, m["decl"])[0] for m in G["members"]
                          if m["mod"] == E and L.decl_lines(reps[E], fE, m["decl"])]
            if not first_in_E or ln <= min(first_in_E):
                at = fE.off(ln)
                ns = namespace_at(fE, ln)
                inc = S.included_at(fE, ln)
                texts = []
                for _, t, names, m in proofs:
                    if m["mod"] != E and (m["proofOwn"] or not set(m["proofMods"]) <= closure(E)):
                        continue
                    if m["mod"] == E and any(reps[E]["declLines"].get(c, [10 ** 9])[0] > ln for c in m["proofOwn"]):
                        continue
                    for ops in (opens_for(m, ns), list(m.get("opens") or [])):
                        txt = lemma_text(G, G["name"], stmt_root, t, names, ops, inc, where)
                        if txt not in texts:
                            texts.append(txt)
                    if len(texts) >= 6:
                        break
                if texts:
                    places.append(dict(kind="after-definition", mod=E, at=at, line=ln, ns=ns, texts=texts))
    # c. before the first member, in the earliest file with a member
    F0 = mf[0]
    if all(F0 == x or F0 in closure(x) for x in mf):
        f0 = files[F0]
        first = min(L.decl_lines(reps[F0], f0, m["decl"])[0] for m in G["members"]
                    if m["mod"] == F0 and L.decl_lines(reps[F0], f0, m["decl"]))
        ns = namespace_at(f0, first)
        inc = S.included_at(f0, first)
        texts = []
        for _, t, names, m in proofs:
            if m["mod"] != F0 and (m["proofOwn"] or not set(m["proofMods"]) <= closure(F0)):
                continue
            mns = m.get("ns") or ""
            mns = "" if mns == "[anonymous]" else mns
            if m["mod"] == F0 and mns == ns and g.get("source"):
                # A3's own form: the member's scope is the place's
                variants = [(g["source"], [])]
            else:
                variants = [(stmt_root, opens_for(m, ns)), (stmt_root, list(m.get("opens") or []))]
            for st, ops in variants:
                for om in ([inc, []] if inc else [[]]):
                    txt = lemma_text(G, G["name"], st, t, names, ops, om, where)
                    if txt not in texts:
                        texts.append(txt)
            if len(texts) >= 6:
                break
        if texts and not any(p["kind"] == "after-definition" and p["mod"] == F0 and p["at"] == S.decl_start(f0, first)
                             for p in places):
            places.append(dict(kind="before-first-member", mod=F0, at=S.decl_start(f0, first), ns=ns, texts=texts))
    if not places:
        return [], "no file that every member's file imports" if not all(
            F0 == x or F0 in closure(x) for x in mf) else "no proof fits at any place"
    return places, None


# ---------------------------------------------------------------- the calls

def full_name(G):
    p = G["places"][G["pi"]]
    if p["kind"] == "library":
        return f"Paclib.{G['name']}"
    ns = p.get("ns") or ""
    return f"{ns}.{G['name']}" if ns else G["name"]


def callee(G, m):
    """How member m names the lemma."""
    if G.get("reuse"):
        full = G["lemma_decl"]
    else:
        full = full_name(G)
    lns = full.rpartition(".")[0]
    cns = m.get("ns") or ""
    cns = "" if cns == "[anonymous]" else cns
    if not lns:
        return full
    if (cns + ".").startswith(lns + "."):
        return full.rpartition(".")[2]
    return "_root_." + full


def call_edits(G, m, f, rep):
    """The candidate edits of member m's call, as in A3."""
    name = callee(G, m)
    sp = S.member_span(rep, f, m)
    if not sp:
        return None, "not found in the file"
    s, e = sp
    lemma = G.get("lemma")
    if m["kind"] == "theorem":
        if re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+)?alias\b", " ".join(f.lines[s:s + 2])):
            return None, "already factored: an alias of the lemma"
        ps = S.proof_start(f, s, e)
        if ps is None:
            return None, "proof not found"
        st = f.byte_col(*ps)
        tries = ["\n  ".join(S.theorem_call(m, name, lemma)), f"intros\n  apply {name} <;> assumption",
                 f"apply {name} <;> assumption"]
        return [(st, f.off(e), f":= by\n  {x}\n".encode()) for x in tries], None
    xs = S.call_args(m, lemma)
    da, db = L.decl_lines(rep, f, m["decl"])
    outside = "\n".join(f.lines[da:s] + f.lines[e:db])
    ps = S.proof_start(f, s, e)
    own_by = ps and f.lines[ps[0]][ps[1] + 2:].strip().startswith("by")
    keep_by = own_by and not re.search(r"\bby\b", outside)
    call = f"@{name} {' '.join(xs)}".rstrip() if xs is not None else None
    tries = ([f":= by exact {call}" if keep_by else f":= {call}"] if call else []) + \
        [f":= by grind [{name}]", f":= by simp [{name}]"]
    es = [S.replace_proof(f, s, e, t) for t in tries]
    es = [x for x in es if x]
    return (es or None), (None if es else "proof not found")


# ---------------------------------------------------------------- building

def lean_env():
    os.makedirs(LIB, exist_ok=True)
    p = os.path.abspath(LIB)
    cur = os.environ.get("LEAN_PATH", "")
    if p not in cur.split(":"):
        os.environ["LEAN_PATH"] = p + (":" + cur if cur else "")


def compile_to_olean(mod, path, olean):
    os.makedirs(os.path.dirname(olean), exist_ok=True)
    r = subprocess.run(["lake", "env", "lean"] + work.lean_args(mod) +
                       ["-o", olean, "-i", olean[:-6] + ".ilean", path], capture_output=True, text=True)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l]
    return r.returncode == 0 and not errs, (r.stdout + r.stderr)[-3000:]


def backup_olean(mod):
    o = os.path.join(OLEAN, mod.replace(".", "/") + ".olean")
    b = os.path.join(BACKUP, mod.replace(".", "/") + ".olean")
    if not os.path.exists(b):
        os.makedirs(os.path.dirname(b), exist_ok=True)
        for ext in (".olean", ".ilean"):
            if os.path.exists(o[:-6] + ext):
                shutil.copy2(o[:-6] + ext, b[:-6] + ext)
    return o


def restore_oleans():
    for b in glob.glob(f"{BACKUP}/**/*.olean", recursive=True) + glob.glob(f"{BACKUP}/**/*.ilean", recursive=True):
        shutil.copy2(b, os.path.join(OLEAN, os.path.relpath(b, BACKUP)))


def library_phase(groups):
    """Place the library lemmas: one staged module per name, all candidates in it, compiled until
    each lemma has a proof that works there or has none (then it moves to its next place)."""
    shutil.rmtree(os.path.join(LIB, STAGE), ignore_errors=True)
    bymod = {}
    for G in groups:
        if G["status"] == "placing" and G["places"][G["pi"]]["kind"] == "library":
            bymod.setdefault(G["places"][G["pi"]]["mod"], []).append(G)
    built = {}
    for libmod, gs in sorted(bymod.items()):
        for G in gs:
            G["ti"] = 0
        live = list(gs)
        for rnd in range(8):
            if not live:
                break
            imports = set()
            for G in live:
                p = G["places"][G["pi"]]
                imports |= set(p["needs"][G["ti"]])
            imports |= {"Mathlib.Tactic"}
            imports = sorted(x for x in imports if x != "Init.Prelude" and not x.startswith("Init."))
            # keep only the imports no other one imports
            imports = [x for x in imports if not any(x != y and x in closure(y) for y in imports)]
            head = "".join(f"import {x}\n" for x in imports) + \
                "\n/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements " \
                "mention only Mathlib and Lean. Not part of paclib until reviewed. -/\n\nnamespace Paclib\n\n"
            blocks, regions = [], []
            for G in live:
                t = G["places"][G["pi"]]["texts"][G["ti"]]
                regions.append((head.count("\n") + sum(b.count(b"\n") for b in blocks),
                                head.count("\n") + sum(b.count(b"\n") for b in blocks) + t.count(b"\n")))
                blocks.append(t)
            text = head.encode() + b"".join(blocks) + b"end Paclib\n"
            path = os.path.join(LIB, libmod.replace(".", "/") + ".lean")
            os.makedirs(os.path.dirname(path), exist_ok=True)
            open(path, "wb").write(text)
            ok, log = compile_to_olean(LEAN_ARGS_MOD[0], path, path[:-5] + ".olean")
            if ok:
                break
            bad = set()
            for l in log.splitlines():
                mm = re.match(r".*?:(\d+):\d+: error", l)
                if mm:
                    ln = int(mm.group(1)) - 1
                    for i, (a, b) in enumerate(regions):
                        if a <= ln < b:
                            bad.add(i)
            if not bad:
                # an error outside every lemma (an import): give up on this module
                for G in live:
                    G.setdefault("errors", []).append(f"library module {libmod}: {log[-300:]}")
                    advance_place(G)
                live = []
                break
            keep = []
            for i, G in enumerate(live):
                if i in bad:
                    G.setdefault("errors", []).append(f"library: {log[-200:]}")
                    if G["ti"] + 1 < len(G["places"][G["pi"]]["texts"]):
                        G["ti"] += 1
                        keep.append(G)
                    else:
                        advance_place(G)
                else:
                    keep.append(G)
            live = keep
        else:
            live = []
        for G in live:
            G["status"] = "placed"
            G["placed_text"] = G["places"][G["pi"]]["texts"][G["ti"]]
        path = os.path.join(LIB, libmod.replace(".", "/") + ".lean")
        if live:
            built[libmod] = path
        else:
            for ext in (".lean", ".olean", ".ilean"):
                if os.path.exists(path[:-5] + ext):
                    os.remove(path[:-5] + ext)
    return built


def advance_place(G):
    G["pi"] += 1
    G["ti"] = 0
    if G["pi"] >= len(G["places"]):
        G["status"] = "failed"
        G["result"] = "the lemma does not compile at any place"


def import_edit(f, libmods):
    last = max((i for i, l in enumerate(f.lines) if re.match(r"\s*import\s", l)), default=-1)
    at = f.off(last + 1)
    return (at, at, "".join(f"import {m}\n" for m in sorted(libmods)).encode())


def file_phase(E, order, groups, reps, files, src0s):
    """Rewrite file E: the lemmas placed in it and the calls of its members."""
    f, rep = files[E], reps[E]
    wp = os.path.join(ROOT, work.rel(E))
    src0 = src0s[E]
    # the calls of E's members
    calls = []   # (G, member index, candidate edits)
    for G in groups:
        if G["status"] in ("failed", "excluded"):
            continue
        for mi, m in enumerate(G["members"]):
            if m["mod"] != E or mi in G["callers_skip"]:
                continue
            if G.get("reuse") and m is G["lemma"]:
                continue
            cands, why = call_edits(G, m, f, rep)
            if not cands:
                G["notes"][mi] = why
                continue
            calls.append(dict(G=G, mi=mi, cands=cands, c=0))
    retried = False
    for rnd in range(12):
        here = [G for G in groups if G["status"] == "placing" and G["places"][G["pi"]]["mod"] == E]
        es = []
        for G in here:
            p = G["places"][G["pi"]]
            es.append(dict(start=p["at"], end=p["at"], text=p["texts"][G["ti"]], tag=("lemma", G["key"]), rec=G))
        live_calls = []
        for c in calls:
            G = c["G"]
            if c["c"] is None:
                continue
            ok_lemma = G.get("reuse") or G["status"] == "placed" or (
                G["status"] == "placing" and G["places"][G["pi"]]["mod"] == E)
            if not ok_lemma:
                continue
            if not G.get("reuse") and G["places"][G["pi"]]["mod"] == E and G["status"] == "placing":
                # the member must come after the lemma
                if c["cands"][c["c"]][0] < G["places"][G["pi"]]["at"]:
                    G["notes"][c["mi"]] = "the member comes before the lemma's place"
                    continue
            a, b, t = c["cands"][c["c"]]
            es.append(dict(start=a, end=b, text=t, tag=("call", G["key"], c["mi"]), rec=c))
            live_calls.append(c)
        used_libs = sorted({G["places"][G["pi"]]["mod"] for c in live_calls for G in [c["G"]]
                            if not G.get("reuse") and G["status"] == "placed"
                            and G["places"][G["pi"]]["kind"] == "library"})
        if used_libs:
            a, b, t = import_edit(f, used_libs)
            es.append(dict(start=a, end=b, text=t, tag=("import",)))
        open(wp, "wb").write(src0)
        kept = batch.apply_batch(E, wp, es) if es else []
        tags = {e["tag"] for e in kept}
        for e in es:
            if e["tag"] not in tags and e.get("error") and isinstance(e.get("rec"), dict):
                e["rec"].setdefault("errors", []).append(e["error"][:200])
        again = False
        failed_lemmas = set()
        for G in here:
            if ("lemma", G["key"]) in tags:
                continue
            failed_lemmas.add(G["key"])
            again = True
            if G["ti"] + 1 < len(G["places"][G["pi"]]["texts"]):
                G["ti"] += 1
            else:
                advance_place(G)
        for c in live_calls:
            G = c["G"]
            if ("call", G["key"], c["mi"]) in tags or G["key"] in failed_lemmas:
                continue
            if c["c"] + 1 < len(c["cands"]):
                c["c"] += 1
                again = True
            else:
                c["c"] = None
        if not again and not retried:
            # an error can be blamed on another edit of the same declaration, so every dropped call
            # whose lemma is in place gets one more try from its first form
            retried = True
            live_ids = {id(c) for c in live_calls}
            for c in calls:
                if c["c"] is None or (id(c) in live_ids and ("call", c["G"]["key"], c["mi"]) not in tags):
                    c["c"] = 0
                    again = True
        if not again:
            break
    # what the last round kept
    for G in here:
        if ("lemma", G["key"]) in tags:
            G["status"] = "placed"
            G["placed_text"] = G["places"][G["pi"]]["texts"][G["ti"]]
        elif G["status"] == "placing" and G["places"][G["pi"]]["mod"] == E:
            advance_place(G)
    for c in live_calls:
        if ("call", c["G"]["key"], c["mi"]) in tags:
            c["G"]["calls"].append(c["mi"])
    for c in calls:
        if c.get("errors") and c["mi"] not in c["G"]["calls"]:
            es = c["errors"]
            c["G"]["notes"][c["mi"]] = "call does not compile: " + es[0] + ("" if len(es) == 1 else " … " + es[-1])
    return open(wp, "rb").read()


def run(order, groups, reps, files, src0s):
    for G in groups:
        G.update(status=G["status0"], pi=0, ti=0, calls=[], notes={}, errors=[], result=G.get("result0"))
        G.pop("placed_text", None)
    built = library_phase(groups)
    finals = {}
    for E in order:
        finals[E] = file_phase(E, order, groups, reps, files, src0s)
        wp = os.path.join(ROOT, work.rel(E))
        o = backup_olean(E)
        ok, log = compile_to_olean(E, wp, o)
        if not ok:
            print(f"{E}: rewritten file does not compile to .olean:\n{log}", flush=True)
    return built, finals


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mods", nargs="*")
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--no-library", action="store_true")
    ap.add_argument("--passes", type=int, default=4)
    a = ap.parse_args()
    order = run_order(a.mods)
    LEAN_ARGS_MOD[0] = order[0]
    lean_env()
    os.makedirs(DATA, exist_ok=True)
    restore_oleans()
    global REPS
    reps, files, src0s, before = {}, {}, {}, {}
    for mod in order:
        inp = os.path.join(IN, work.rel(mod))
        wp = os.path.join(ROOT, work.rel(mod))
        os.makedirs(os.path.dirname(wp), exist_ok=True)
        shutil.copy(inp, wp)
        src0s[mod] = open(inp, "rb").read()
        files[mod] = L.File(src0s[mod])
        print(f"== {mod}: statements", flush=True)
        reps[mod] = run_same(mod, a.fresh)
        before[mod] = hoist.census(mod, ROOT)
    REPS = reps
    groups = join(order, reps, files)
    words = corpus_words()
    taken = set()
    for G in sorted(groups, key=lambda G: (-len(G["files"]), -len(G["members"]))):
        g = G["info"]
        thms = [m for m in G["members"] if m["kind"] == "theorem"]
        G["callers_skip"] = set()
        G["status0"] = "placing"
        existing = [c["taken"] for c in g["names"] if c.get("same") and c.get("taken")
                    and c["taken"] not in {m["decl"] for m in G["members"]}]
        if thms:
            t = thms[0]
            G.update(reuse=True, lemma=t, lemma_decl=t["decl"], name=t["decl"], need=1, places=[])
            tf = t["mod"]
            tl = L.decl_lines(reps[tf], files[tf], t["decl"])
            for i, m in enumerate(G["members"]):
                if m is t:
                    continue
                before_t = order.index(m["mod"]) < order.index(tf) or (
                    m["mod"] == tf and tl and S.pos(reps[tf], files[tf], m) <= tl[1] - 1)
                if before_t:
                    G["callers_skip"].add(i)
            G["status0"] = "placed"
            G["placement"] = dict(kind="existing theorem", mod=tf)
        elif existing:
            G.update(reuse=True, lemma=None, lemma_decl=existing[0], name=existing[0], need=1, places=[])
            G["status0"] = "placed"
            G["placement"] = dict(kind="already in Mathlib or Lean")
        else:
            G["name"] = S.choose_name(g, taken, lambda n: n not in words)
            G["need"] = 2
            ps, why = place(G, order, files, reps, lib_ok=not a.no_library)
            G["places"] = ps
            if not ps:
                G["status0"] = "failed"
                G["result0"] = why
    excluded = set()
    try:
        for attempt in range(a.passes):
            for G in groups:
                if G["key"] in excluded:
                    G["status0"] = "excluded"
            built, finals = run(order, groups, reps, files, src0s)
            new_ex = {G["key"] for G in groups if G["status"] == "placed" and not G.get("reuse")
                      and len(G["calls"]) < G["need"]}
            for G in groups:
                if G["key"] in new_ex - excluded:
                    print(f"   {G['name']}: {len(G['calls'])} calls; {G['notes']}"[:1500], flush=True)
            if not new_ex - excluded:
                break
            print(f"-- {len(new_ex - excluded)} new lemmas with too few calls; again without them", flush=True)
            excluded |= new_ex
        # the gate
        gate = {}
        hyg = lambda t: re.sub(r"\._@\.[^\s:()]*?\._hyg\.\d+", "", t)
        for mod in order:
            rc0, e0, O, _ = work.extract(mod, None, "/tmp/a4-orig")
            rc1, e1, P, _ = work.extract(mod, ROOT, "/tmp/a4-new")
            on = {r["name"]: hyg(r["type"]) for r in O}
            pn = {r["name"]: hyg(r["type"]) for r in P}
            changed = [x for x in on if pn.get(x) != on[x]]
            after = hoist.census(mod, ROOT)
            hf = lambda c: {x["theorem"] for x in c["hformList"] if x["hform"]}
            left = sorted(hf(before[mod]) - hf(after))
            gate[mod] = dict(elabErrors=e1, statementsChanged=changed, hformBefore=before[mod]["hform"],
                             hformAfter=after["hform"], leftHForm=left, tacticTheorems=after["tacticTheorems"],
                             ok=e1 == 0 and not changed and not left)
            print(f"{mod}: gate {'ok' if gate[mod]['ok'] else 'FAILED'} {gate[mod]}", flush=True)
            os.makedirs(EDITS, exist_ok=True)
            rel = work.rel(mod)
            final = open(os.path.join(ROOT, rel), encoding="utf-8").read()
            open(f"{EDITS}/{mod}.patch", "w").writelines(difflib.unified_diff(
                src0s[mod].decode().splitlines(keepends=True), final.splitlines(keepends=True),
                fromfile=f"a/{rel}", tofile=f"b/{rel}"))
        for libmod, path in built.items():
            ok, log = compile_to_olean(order[0], path, path[:-5] + ".olean")
            gate[libmod] = dict(ok=ok, library=True)
        shutil.rmtree(KEEP, ignore_errors=True)
        for libmod, path in built.items():
            dst = os.path.join(KEEP, "Paclib", os.path.relpath(path, os.path.join(LIB, STAGE)))
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copy(path, dst)
        json.dump(gate, open(f"{DATA}/gate.json", "w"), indent=1)
    finally:
        restore_oleans()
    # the report
    out = []
    for G in groups:
        kept = G["status"] == "placed" and len(G["calls"]) >= G["need"]
        p = G["places"][G["pi"]] if G.get("places") and G.get("pi", 0) < len(G["places"]) else None
        if G.get("reuse"):
            placement = G["placement"]
        elif p:
            placement = dict(kind=p["kind"], mod=p["mod"], line=p.get("line"))
        else:
            placement = None
        res = ("kept, called %d times" % len(G["calls"]) if kept else
               G.get("result") or ("excluded: too few calls" if G["key"] in excluded else
                                   f"reverted: used {len(G['calls'])} time(s)" if G["status"] == "placed" else G["status"]))
        out.append(dict(
            key=G["key"], name=G["name"], new=not G.get("reuse"), statement=G["info"].get("source") or G["info"]["display"],
            files=G["files"], members=[dict(mod=m["mod"], decl=m["decl"], kind=m["kind"], step=m["step"]) for m in G["members"]],
            names=[c["name"] + (" (taken)" if c.get("taken") else "") for c in G["info"]["names"]],
            placement=placement, result=res, kept=kept,
            calls=[dict(mod=G["members"][i]["mod"], decl=G["members"][i]["decl"], step=G["members"][i]["step"]) for i in G["calls"]],
            proof=(G.get("placed_text") or b"").decode() if kept else "",
            notes={str(k): v for k, v in G["notes"].items()}, errors=G.get("errors", [])[:6]))
    json.dump(dict(files=order, groups=out), open(f"{DATA}/cross.json", "w"), indent=1, ensure_ascii=False)
    nk = [x for x in out if x["kept"]]
    print(json.dumps(dict(groups=len(out), acrossFiles=sum(len(x["files"]) > 1 for x in out),
                          kept=len(nk), keptAcross=sum(len(x["files"]) > 1 for x in nk),
                          calls=sum(len(x["calls"]) for x in nk)), ensure_ascii=False))


REPS = {}
LEAN_ARGS_MOD = [None]   # a module of the run, for the `lean` options of a staged library module

if __name__ == "__main__":
    main()
