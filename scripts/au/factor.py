#!/usr/bin/env python3
"""Turn the repeats of a Lean project into lemmas (docs/factor.md).

For each file, in this order:
  near    statements that are cases of one general lemma (docs/join.md)
  same    statements that are the same up to renaming, within a file and before all else across the given files
  inside  steps of one proof that are cases of one lemma (docs/repeats.md)
`paclib factor` finds them and writes each as a lemma and its uses. This script puts the lemma before its first use, replaces each proof by a
call, compiles the file, and takes back what does not compile. A lemma stays if at least two places use it. At the end every statement and
definition of the file has to be what it was.

usage: factor.py --out DIR [--project DIR] [--exe PACLIB] [--ways same,near,inside] [--short] [--seconds N] [--jobs N]
                 [--opt=-Dname=value]... [--source-root DIR]... [--write] FILE|FOLDER|MODULE...

The project has to be built, with paclib's version of Lean. Nothing in it changes without --write. DIR gets the new files (work/), a patch for each
(MODULE.patch), and what was done and what was not (report.md, report.json).
"""
import argparse, collections, difflib, glob, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, tomllib
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
WIDTH = 100
SHORT = 60      # a proof of at most this many subterms is short (as in scripts/au/sources/report.py)


def load_same():
    """The functions of A3 that find a step in the text. Their module reads its tables from paclib's folder."""
    here = os.getcwd()
    os.chdir(REPO)
    try:
        spec = importlib.util.spec_from_file_location("au_same", os.path.join(HERE, "same.py"))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        return m
    finally:
        os.chdir(here)


S = load_same()
L = S.L


# ---------------------------------------------------------------- the project

class Project:
    def __init__(self, a):
        self.dir = os.path.abspath(a.project)
        self.exe = os.path.abspath(a.exe)
        self.out = os.path.abspath(a.out)
        self.work = os.path.join(self.out, "work")
        self.seconds = a.seconds
        self.ways = a.ways.split(",")
        self.every = False
        self.cache = {}
        self.done = set()       # the places that call a new lemma
        r = subprocess.run(["lake", "env", "env", "-0"], cwd=self.dir, capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"`lake env` fails in {self.dir}:\n{r.stderr[-1500:]}")
        self.env = dict(kv.split("=", 1) for kv in r.stdout.split("\0") if "=" in kv)
        self.roots, self.opts = [self.dir] + [os.path.abspath(r) for r in a.source_root], list(a.opt)
        toml = os.path.join(self.dir, "lakefile.toml")
        if os.path.exists(toml):
            cfg = tomllib.load(open(toml, "rb"))
            self.options(cfg.get("leanOptions", {}))
            for lib in cfg.get("lean_lib", []):
                if "srcDir" in lib:
                    self.roots.append(os.path.join(self.dir, lib["srcDir"]))
        self.overlay = None

    def options(self, table, prefix=""):
        for k, v in table.items():
            if isinstance(v, dict):
                self.options(v, prefix + k + ".")
            # warnings are not what this is about
            elif "linter" not in prefix + k and k != "warningAsError":
                self.opts.append(f"-D{prefix}{k}={str(v).lower() if isinstance(v, bool) else v}")

    def source(self, mod):
        for r in self.roots:
            p = os.path.join(r, mod.replace(".", "/") + ".lean")
            if os.path.exists(p):
                return p
        return None

    def module(self, path):
        path = os.path.abspath(path)
        for r in sorted(self.roots, key=len, reverse=True):
            if path.startswith(r + os.sep):
                return os.path.relpath(path, r)[:-5].replace(os.sep, ".")
        sys.exit(f"{path} is not in the project")

    def copy(self, mod):
        return os.path.join(self.work, mod.replace(".", "/") + ".lean")

    def imports(self, mod, memo={}):
        """The modules of the project that `mod` imports, directly or not."""
        if mod not in memo:
            memo[mod] = set()
            p = self.source(mod)
            if p:
                text = open(p, encoding="utf-8").read()
                for m in re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s]+)", text, re.M):
                    if self.source(m):
                        memo[mod] |= {m} | self.imports(m)
        return memo[mod]

    def lean(self, mod, path, extra=()):
        return subprocess.run(["lean"] + self.opts + list(extra) + [path], cwd=self.dir, env=self.env, capture_output=True, text=True)

    def errors(self, mod, path):
        """As `batch.compile_errors`: the lines with errors, and the output."""
        r = self.lean(mod, path)
        out = r.stdout + r.stderr
        lines = [int(m.group(1)) for m in re.finditer(r"^.*?:(\d+):\d+: error", out, re.M)]
        return (None if r.returncode and not lines else lines), out

    def find(self, mod, way=None):
        """The repeats of one kind in the copy of a module, and what is known about the file. All kinds are found at once, and again when the
        copy has changed."""
        now = hashlib.sha256(open(self.copy(mod), "rb").read()).hexdigest()
        if self.cache.get(mod, (None,))[0] != now:
            self.cache[mod] = (now, self.search(mod))
        rows = [json.loads(l) for l in self.cache[mod][1]]
        return [r for r in rows[:-1] if r["way"] == way], rows[-1]

    def search(self, mod):
        out = os.path.join(self.out, "found", f"{mod}.jsonl")
        os.makedirs(os.path.dirname(out), exist_ok=True)
        cmd = [self.exe, "factor", "--ways", ",".join(self.ways), "--out", out, "--seconds", str(self.seconds), "--file", self.copy(mod)] + \
            (["--all"] if self.every else []) + self.opts + [mod]
        r = subprocess.run(cmd, cwd=self.dir, env=self.env, capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError(f"paclib factor fails on {mod}:\n{(r.stdout + r.stderr)[-1500:]}")
        return list(open(out, encoding="utf-8"))

    def rebuild(self, mod):
        """Compile the new copy of a module for the files after it. The project's own build stays as it is."""
        rel = mod.replace(".", "/") + ".olean"
        if not self.overlay:
            self.overlay = os.path.join(self.out, "overlay")
            shutil.rmtree(self.overlay, ignore_errors=True)
            paths = self.env["LEAN_PATH"].split(":")
            k = next((i for i, p in enumerate(paths) if os.path.exists(os.path.join(self.dir, p, rel))), None)
            if k is None:
                raise RuntimeError(f"{mod} is not built")
            # Lean looks for all modules with the same first name in one folder, so this has the others as links
            subprocess.run(["cp", "-rs", os.path.join(os.path.abspath(os.path.join(self.dir, paths[k])), "."), self.overlay + "/"], check=True) \
                if os.makedirs(self.overlay) is None else None
            paths[k] = self.overlay
            self.env["LEAN_PATH"] = ":".join(paths)
        o = os.path.join(self.overlay, rel)
        for p in glob.glob(glob.escape(o[:-6]) + ".*"):
            os.remove(p)
        r = self.lean(mod, self.copy(mod), ["-R", self.work, "-o", o, "-i", o[:-6] + ".ilean"])
        if r.returncode:
            raise RuntimeError(f"{mod} does not compile:\n{(r.stdout + r.stderr)[-1500:]}")


# ---------------------------------------------------------------- text

def fold(text, first, rest):
    """`text` in lines of at most WIDTH characters: the first one starts at column `first`, the others at `rest`. A line is broken at a blank
    in as few brackets as there is one, and not near its start."""
    lines, col = [], first
    while col + len(text) > WIDTH:
        depth, best = 0, None
        for i, c in enumerate(text):
            if c == " " and i + col > WIDTH and best is not None:
                break
            depth += (c in "([{⟨") - (c in ")]}⟩")
            if c == " " and (i + col <= WIDTH or best is None):
                # not before a colon, which ends a line
                k = (i < (WIDTH - col) / 3, depth + (text[i + 1:i + 2] == ":"), -i)
                if best is None or k < best[0]:
                    best = (k, i)
        if best is None:
            break
        lines.append(text[:best[1]])
        text, col = text[best[1] + 1:], rest
    return ("\n" + " " * rest).join(lines + [text])


def span(rep, f, m):
    """Lines [s, e) of a place."""
    if m["kind"] != "inner":
        return S.member_span(rep, f, m)
    dl = L.decl_lines(rep, f, m["decl"])
    if not dl:
        return None
    k = 0
    for ln in range(dl[0], dl[1]):
        mm = re.match(r"(\s*(?:·\s*)?)have(?:\s+(" + L.IDENT + r")|\s*(?=:))", f.lines[ln])
        if mm and (mm.group(2) or "this") == m["step"]:
            if k == m["stepOcc"]:
                return ln, f.extent(ln, len(mm.group(1)), dl[1])
            k += 1
    return None


def own_ns(u):
    return u.get("ns") or ""


def called(full, u):
    """How a place names the lemma."""
    ns = own_ns(u)
    while ns:
        if full.startswith(ns + "."):
            return full[len(ns) + 1:]
        ns = ns.rpartition(".")[0]
    return "_root_." + full if "." in full else full


def arguments(g, vi, u):
    """The arguments of the lemma at a place, and which of them are explicit."""
    if g.get("target") is not None:
        # an existing theorem: its binders in its own order
        t = g["order_of"][g["target"]]
        n = len(u["args"])
        perm, ex = t["perm"], t["explicit"]
        j = next((i for i, k in enumerate(perm) if k >= n), len(perm))
        if any(k < n for k in perm[j:]):
            return None
        return [u["args"][k] for k in perm[:j]], ex[:j]
    if g.get("existing"):
        return u["args"], g["existingExplicit"]
    ex = g["variants"][vi]["explicit"]
    return u["args"], ex + [True] * (len(u["args"]) - len(ex))


def calls(g, vi, u, name):
    r = arguments(g, vi, u)
    if r is None:
        return []
    args, ex = r
    own = u["intro"] if u["kind"] != "theorem" else []
    if own:
        # the step says `∀ i, …`: `lemma a` if `i` comes last, or else `fun i => lemma a i b`
        k = len(args) - len(own)
        if args[k:] == own and not any(re.search(r"(?<![\w.'])" + re.escape(x) + r"(?![\w'])", y) for x in own for y in args[:k]):
            args, ex = args[:k], ex[:k]
        else:
            return [f"fun {' '.join(own)} => " + c for c in calls(g, vi, dict(u, intro=[]), name)]
    nice = " ".join([name] + [x for x, e in zip(args, ex) if e])
    full = " ".join(["@" + name] + args)
    return [nice] if nice == full[1:] and not args else [nice, full]


def use_edits(rep, f, g, vi, u, name):
    """What can stand in place of the proof at a place, the best first: (start, end, text)."""
    sp = span(rep, f, u)
    if not sp:
        return None, "not found in the file"
    s, e = sp
    if u["kind"] == "theorem" and re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:protected\s+)?alias\b", " ".join(f.lines[s:s + 2])):
        return None, "an alias"
    ps = S.proof_start(f, s, e)
    if not ps:
        return None, "its proof was not found"
    cs = calls(g, vi, u, name)
    col = L.indent(f.lines[s])
    by = f.lines[ps[0]][ps[1] + 2:].strip().startswith("by") or (not f.lines[ps[0]][ps[1] + 2:].strip() and ps[0] + 1 < e and f.lines[ps[0] + 1].strip().startswith("by"))
    out = []
    if u["kind"] == "theorem":
        intro = [x for x in u["intro"]]
        for c in cs:
            if intro:
                out.append(f":= by\n  intro {' '.join(intro)}\n  exact " + fold(c, 8, 4))
            out.append((":= by\n  exact " + fold(c, 8, 4)) if by else ":=\n  " + fold(c, 2, 4))
        out += [f":= by\n  intros\n  apply {name} <;> assumption"]
    else:
        # a declaration without any other `by` stays a proof by tactics
        da, db = L.decl_lines(rep, f, u["decl"])
        outside = "\n".join(f.lines[da:s] + f.lines[e:db])
        keep = by and not re.search(r"\bby\b", outside)
        at = len(f.lines[ps[0]][:ps[1]]) + 3
        for c in cs:
            head = "by exact " if keep else ""
            if at + len(head + c) <= WIDTH:
                out.append(":= " + head + c)
            else:
                out.append(f":={' by exact' if keep else ''}\n" + " " * (col + 4) + fold(c, col + 4, col + 6))
        out += [f":= by grind [{name}]"]
    a, b = f.byte_col(*ps), f.off(e)
    return [(a, b, (t + "\n").encode()) for t in out], None


def put_in(text, pairs):
    """`text` with the second of each pair for the first, as whole words."""
    # `Dir.X` may be written `.X`
    pairs = [*pairs, *([a[a.rindex("."):], b] for a, b in pairs if re.fullmatch(r"[\w.']+\.[A-Za-z_][\w']*", a))]
    for a, b in sorted(pairs, key=lambda p: -len(p[0])):
        text = re.sub(r"(?<![\w.'])" + re.escape(a) + r"(?![\w'])", lambda _: b, text)
    return text


def own_statement(f, rep, g, v):
    """What the step whose proof is taken says, as the file has it: a person writes it better than Lean prints it."""
    # in a general lemma the constants have gone, and the text may write them in many ways
    if v["put"] or v["member"] is None or g["uses"][v["member"]]["mod"] != f.mod or g["uses"][v["member"]]["kind"] == "theorem":
        return None
    sp = span(rep, f, g["uses"][v["member"]])
    ps = sp and S.proof_start(f, *sp)
    if not ps:
        return None
    text = " ".join("\n".join(f.lines[sp[0]:ps[0]] + [f.lines[ps[0]][:ps[1]]]).split())
    m = re.match(r"(?:· )?have (?:" + L.IDENT + r" )?: (.*)$", text)
    return unfold(m.group(1), local_values(f, rep, g["uses"][v["member"]], sp[0]), v["binders"]) if m and "--" not in text else None


def local_values(f, rep, u, line):
    """The `let`s and `set`s above a step, as (name, value). A lemma does not have them."""
    dl, out = L.decl_lines(rep, f, u["decl"]), []
    for ln in range(dl[0], line):
        m = re.match(r"(\s*(?:· )?)(?:let|set)\s+(" + L.IDENT + r")\s*(:.*)?:= ?(.*)$", f.lines[ln])
        if m and not (m.group(3) or "").count(":=") and f.extent(ln, len(m.group(1)), dl[1]) == ln + 1:
            x = re.sub(r"\s+with\s+(?:←\s*)?" + L.IDENT + r"\s*$", "", m.group(4)).strip()
            if x and "--" not in x:
                ty = (m.group(3) or "").strip()
                out.append((m.group(2), f"({x} {ty})" if ty else f"({x})" if " " in x else x))
    return out


def unfold(text, values, binders):
    """`text` with the values of the local definitions that are not variables of the lemma."""
    for x, v in reversed(values):
        if not re.search(r"(?<![\w.'])" + re.escape(x) + r"(?![\w'])", binders):
            text = put_in(text, [(x, v)])
    return text


CLOSED = re.compile(r"\bby (?:decide|simp|norm_num|omega|positivity|grind|trivial)(?=[)\s⟩,]|$)")


def proof_lines(f, rep, g, v, given=False):
    """The proof of a variant as lines of tactics. With `given`, what a tactic proves about the constants is a hypothesis of the lemma."""
    if v["member"] is not None:
        u = g["uses"][v["member"]]
        sp = span(rep, f, u)
        if not sp or u["mod"] != f.mod:
            return None
        t = S.proof_text(f, *sp)
        if t is None:
            return None
        t = put_in(unfold(t, local_values(f, rep, u, sp[0]), v["binders"]), v["put"])
        return "".join(f"  {x}\n" for x in v["pre"]) + (CLOSED.sub("by assumption", t) if given else t)
    return None if v["proof"] is None else "\n".join("  " + fold(x, 2, 6) for x in v["proof"])


NOTE = {"same": "the same statement {k} times", "near": "one lemma for {k} statements", "inside": "one lemma for {k} steps of a proof"}


def lemma_texts(f, rep, g, name, first):
    """The ways to write the lemma, each with the variant that it is."""
    out = []
    inc = S.included_at(f, first)
    todo = []
    for vi, v in enumerate(g["variants"]):
        for given in ([False, True] if v["put"] else [False]):
            p = proof_lines(f, rep, g, v, given)
            if p is not None and (vi, v, p) not in todo:
                todo.append((vi, v, p))
    for vi, v, p in todo:
        lv = ".{" + ", ".join(v["levels"]) + "}" if v["levels"] else ""
        p = re.sub(r"(?m)^(\s*)exact\n\s*", r"\1exact ", p)
        m = re.fullmatch(r"  exact ([^\n]*(?:\n    [^\n]*)*)", p) if p.count("\n  exact ") == 0 else None
        doc = f"/-- Written by `paclib factor`: {NOTE[g['way']].format(k=len(g['uses']))}. -/\n"
        for c in dict.fromkeys([own_statement(f, rep, g, v) or v["conclusion"], v["conclusion"]]):
            binders, end = f"theorem {name}{lv} {v['binders']}{' ' if v['binders'] else ''}:", " :=" if m else " := by"
            head = fold(f"{binders} {c}{end}", 0, 4)
            if "\n" in head and "\n" not in c and not head.endswith(f"{c}{end}"):
                # rather a line of its own than a break inside the statement
                head = fold(binders, 0, 4) + "\n    " + fold(c + end, 4, 6)
            body = f"{head}\n  {m.group(1)}" if m else f"{head}\n{p}"
            for o in ([f"omit {' '.join(inc)} in\n", ""] if inc else [""]):
                out.append(((o + doc + body + "\n\n").encode(), vi))
    return out


# ---------------------------------------------------------------- one file

def start(g):
    return dict(way=g["way"], statement=g["statement"], uses=[f"{u['mod']}: {u['decl']}" + (f" / {u['step']}" if u["step"] else "") for u in g["uses"]])


def plan(f, rep, groups, taken, log):
    """A plan for each group, in the form that `same.apply` carries out."""
    plans, used = [], []
    for g in groups:
        here = [u for u in g["uses"] if u["mod"] == f.mod]
        pos = {id(u): span(rep, f, u) for u in here}
        here = [u for u in here if pos[id(u)]]
        here.sort(key=lambda u: pos[id(u)][0])
        if not here:
            continue
        p = dict(g=g, insts=[], skip=False, choice={}, text=b"", at=0, need=0)
        line = -1
        if g.get("full"):                                    # written in an earlier file, or a theorem there
            pass
        elif g.get("existing"):
            g["full"] = g["existing"]
            line = L.decl_lines(rep, f, g["existing"])[1] - 1
        elif g.get("target") is not None:
            t = g["uses"][g["target"]]
            g["full"] = t["decl"]
            line = L.decl_lines(rep, f, t["decl"])[1] - 1
        else:
            first = min(L.decl_lines(rep, f, u["decl"])[0] for u in here)
            name = S.choose_name(g, taken, lambda n: not S.uses_name(f.src.decode(), n))
            ns = own_ns(min(here, key=lambda u: pos[id(u)][0]))
            g["full"] = f"{ns}.{name}" if ns else name
            g["new"], g["home"] = True, f.mod
            texts = lemma_texts(f, rep, g, name, first)
            if not texts:
                g["dead"] = "there is no text for its statement or its proof"
                continue
            p.update(texts=[t for t, _ in texts], vis=[v for _, v in texts], ti=0, text=texts[0][0], at=S.decl_start(f, first))
        # of two general lemmas from one pair, the second one stays without calls
        p["need"] = 0 if g.get("second") or len({u["mod"] for u in g["uses"]}) > 1 else 2 if g.get("new") else 1
        for u in here:
            if u["decl"] == g["full"] and u["kind"] == "theorem":
                continue
            if pos[id(u)][0] <= line:
                p["insts"].append(dict(m=u, why="it is before the theorem that it would call, or in it", cands=[]))
                continue
            vi = p["vis"][0] if p.get("vis") else g.get("vi", 0)
            es, why = use_edits(rep, f, g, vi, u, called(g["full"], u))
            if es:
                sp = (min(x[0] for x in es), max(x[1] for x in es))
                if any(a < sp[1] and sp[0] < b for a, b in used):
                    es, why = None, "it overlaps another repeat"
            if not es:
                p["insts"].append(dict(m=u, why=why, cands=[]))
                continue
            p["insts"].append(dict(m=u, why="", cands=es, span=sp))
        live = [i for i in p["insts"] if i["cands"]]
        if len(live) < p["need"]:
            p["skip"], p["result"] = True, "fewer than two places can call it" if g.get("new") else "no place can call it"
        else:
            for i in live:
                used.append(i["span"])
                p["choice"][id(i)] = 0
        plans.append(p)
    return plans


def read(pr, mod):
    f = L.File(open(pr.copy(mod), "rb").read())
    f.mod = mod
    return f


def where(mod, u):
    return mod, u["decl"], u["step"], u["stepOcc"]


def carry_out(pr, mod, rep, groups, taken):
    """Write the lemmas and the calls of `groups` into the copy of `mod`. Returns how many calls were written."""
    f = read(pr, mod)
    plans = plan(f, rep, groups, taken, None)
    if not any(not p["skip"] for p in plans):
        tags = set()
    else:
        tags = S.apply(mod, pr.copy(mod), f.src, plans, compile=pr.errors)
    for pi, p in enumerate(plans):
        g = p["g"]
        if p["text"] and p["skip"]:
            g["dead"] = (p.get("result") or "left out") + "".join(f" ({x})" for x in p.get("errors", [])[:1])
        if p["text"] and not p["skip"]:
            g["vi"], g["text"] = p["vis"][p["ti"]], p["text"].decode()
        for ii, it in enumerate(p["insts"]):
            u = it["m"]
            if (pi, ii) in tags and not p["skip"]:
                c = it["cands"][p["choice"][id(it)]]
                pr.done.add(where(mod, u))
                g["calls"].append(dict(place=f"{mod}: {u['decl']}" + (f" / {u['step']}" if u["step"] else ""), text=c[2].decode(), saved=c[1] - c[0] - len(c[2])))
            else:
                g["missed"].append(dict(place=f"{mod}: {u['decl']}" + (f" / {u['step']}" if u["step"] else ""),
                                        why=it.get("why") or "; ".join(it.get("errors", [])[-2:])[:400] or "the lemma was left out"))
    return len(tags)


def prepare(g, mod=None):
    g.update(calls=[], missed=[])
    if mod:
        for u in g["uses"]:
            u["mod"] = mod
    return g


def drop_gone(pr, mod, groups):
    """Take out the steps that nothing needs any more, as far as the file compiles without them."""
    names = {(g["uses"][0]["decl"], s) for g in groups if g["calls"] for s in g.get("gone", [])}
    if not names:
        return
    _, rep = pr.find(mod)
    f = read(pr, mod)
    edits = []
    for d, s in names:
        sp = span(rep, f, dict(kind="inner", decl=d, step=s, stepOcc=0))
        if sp:
            edits.append(dict(start=f.off(sp[0]), end=f.off(sp[1]), text=b""))
    if edits:
        S.batch.apply_batch(mod, pr.copy(mod), edits, compile=pr.errors)


# ---------------------------------------------------------------- the three ways

def select(g, ids):
    """Only the places `ids` of a group."""
    keep = {i: n for n, i in enumerate(ids)}
    g["uses"] = [g["uses"][i] for i in ids]
    g["order_of"] = [g["order_of"][i] for i in ids]
    g["variants"] = [dict(v, member=keep[v["member"]]) for v in g["variants"] if v["member"] in keep]


def places(f, rep, g):
    """Keep the places that the text of the file has. After `wlog`, the rest of a proof is twice in the proof term."""
    at, ids = set(), []
    for i, u in enumerate(g["uses"]):
        sp = span(rep, f, u)
        same = (u["decl"], u["step"], u["size"], *u["args"])
        if not sp or sp in at:
            continue
        if u["step"]:
            a, b = L.decl_lines(rep, f, u["decl"])
            if same in at and re.search(r"\bwlog\b", "\n".join(f.lines[a:b])):
                continue
        at |= {sp, same}
        ids.append(i)
    if len(ids) < len(g["uses"]):
        keep = {i: n for n, i in enumerate(ids)}
        g["uses"] = [g["uses"][i] for i in ids]
        g["variants"] = [dict(v, member=keep.get(v["member"])) for v in g["variants"] if v["member"] is None or v["member"] in keep]
        if g.get("order"):
            g["order"] = [g["order"][i] for i in ids]
    return g


def pass_same(pr, mods, short, jobs, report, across=False):
    """Repeats within the files and across them, or with `across` only those of several files."""
    with ThreadPoolExecutor(jobs) as ex:
        found = dict(zip(mods, ex.map(lambda m: pr.find(m, "same"), mods)))
    base = {m: open(pr.copy(m), "rb").read() for m in mods}
    files = {m: read(pr, m) for m in mods}
    banned = set()
    done = set(pr.done)
    for _ in range(4):
        groups = collections.OrderedDict()
        for m in mods:
            for row in found[m][0]:
                row = places(files[m], found[m][1], json.loads(json.dumps(row)))
                if not row["uses"]:
                    continue
                for u in row["uses"]:
                    u["mod"] = m
                g = groups.get(row["key"])
                if g is None:
                    groups[row["key"]] = dict(row, order_of=list(row["order"]))
                else:
                    k = len(g["uses"])
                    g["uses"] += row["uses"]
                    g["order_of"] += row["order"]
                    g["call"] = g["call"] or row["call"]
                    g["variants"] += [dict(v, member=v["member"] + k) for v in row["variants"]]
                    g["names"] += row["names"]
        gs = []
        for g in groups.values():
            old = [i for i, u in enumerate(g["uses"]) if where(u["mod"], u) in done]
            if old:
                select(g, [i for i in range(len(g["uses"])) if i not in old])
            if len(g["uses"]) < 2 or g["key"] in banned or across and len({u["mod"] for u in g["uses"]}) < 2:
                continue
            g = prepare(g)
            if sum(u["size"] > SHORT for u in g["uses"]) < 2 and not short:
                report.append(dict(start(g), result="left out: all of the proofs are short, or all but one"))
                continue
            if g["call"] and not short and not any(u["kind"] == "theorem" for u in g["uses"]):
                report.append(dict(start(g), result="left out: one call of a lemma proves it"))
                continue
            # a file has to import the one that has the lemma
            home = next((m for m in mods if any(u["mod"] == m for u in g["uses"])))
            out = {u["mod"] for u in g["uses"]} - {home} - {m for m in mods if home in pr.imports(m)}
            if out:
                g["elsewhere"] = sorted(out)
                select(g, [i for i, u in enumerate(g["uses"]) if u["mod"] not in out])
                if len(g["uses"]) < 2:
                    report.append(dict(start(g), result=f"left out: {home} and {', '.join(g['elsewhere'])} do not import one another"))
                    continue
            g["target"] = next((i for i, u in enumerate(g["uses"]) if u["kind"] == "theorem" and u["mod"] == home), None)
            gs.append(g)
        taken = set()
        for k, m in enumerate(mods):
            open(pr.copy(m), "wb").write(base[m])
            mine = [g for g in gs if not g.get("dead") and any(u["mod"] == m for u in g["uses"])]
            mine.sort(key=lambda g: -len(g["uses"]))
            n = carry_out(pr, m, found[m][1], mine, taken) if mine else 0
            if (n or pr.overlay) and any(m in pr.imports(x) for x in mods[k + 1:]):
                pr.rebuild(m)
        lonely = {g["key"] for g in gs if g.get("new") and not g.get("dead") and len(g["calls"]) < 2}
        if not lonely:
            break
        for g in gs:
            if g["key"] in lonely:
                report.append(finish(dict(g, dead="fewer than two places can call it")))
        banned |= lonely
    report += [finish(g) for g in gs if g["key"] not in banned]


def finish(g):
    r = start(g)
    if g.get("dead"):
        r["result"] = "left out: " + g["dead"]
    elif not g["calls"] and not g.get("second"):
        r["result"] = "left out: no place can call it"
    else:
        r["result"] = "lemma" if g.get("new") else "calls"
        r["second"] = bool(g.get("second"))
        r.update(name=g["full"], text=g.get("text", ""), calls=g["calls"], saved=sum(c["saved"] for c in g["calls"]) - len(g.get("text", "").encode()))
    r["missed"] = g["missed"]
    if g.get("elsewhere"):
        r["elsewhere"] = g["elsewhere"]
    return r


def pass_one(pr, mod, way, report):
    """Repeats that were found in one file: near ones, and those inside one proof."""
    rows, rep = pr.find(mod, way)
    gs, pairs, f = [], set(), read(pr, mod)
    for g in rows:
        n = len(g["uses"])
        places(f, rep, g)
        if len(g["uses"]) < n and (not [u for u in g["uses"] if u["decl"] != g["existing"]] if g.get("existing") else len(g["uses"]) < 2):
            continue
        pair = json.dumps(sorted([u["decl"], u["step"], u["stepOcc"]] for u in g["uses"]))
        g["second"] = bool(g.get("second")) and pair in pairs
        pairs.add(pair)
        prepare(g, mod)
        if g.get("outcome") in ("known", "shallow"):
            report.append(dict(start(g), result="left out: " + ("the one calls the other already" if g["outcome"] == "known" else "one call proves the general lemma")))
            continue
        gs.append(g)
    if gs:
        carry_out(pr, mod, rep, gs, set())
        if way == "inside":
            drop_gone(pr, mod, gs)
    report += [finish(g) for g in gs]


def check(pr, mod, before):
    """What is wrong with the new file: it does not compile, or something in it is not what it was."""
    if open(pr.copy(mod), "rb").read() == open(pr.source(mod), "rb").read():
        return []
    bad, _ = pr.errors(mod, pr.copy(mod))
    if bad or bad is None:
        return ["it does not compile"]
    _, rep = pr.find(mod)
    after = rep["content"]
    out = [f"{n} is gone" if n not in after else f"{n} has changed" for n, c in before.items() if after.get(n) != c]
    return out + [f"{n} uses sorry" for n, c in after.items() if n not in before and c[2] == "true"]


def write_report(pr, mods, report, problems):
    json.dump(dict(modules=mods, problems=problems, repeats=report), open(os.path.join(pr.out, "report.json"), "w"), indent=1, ensure_ascii=False)
    kept = [r for r in report if r.get("name")]
    md = [f"# Repeats turned into lemmas\n\n{len(mods)} files, {len(report)} repeats: {sum(r['result'] == 'lemma' for r in kept)} new lemmas, "
          f"{sum(r['result'] == 'calls' for r in kept)} theorems that were there already, {sum(len(r['calls']) for r in kept)} calls.\n"]
    for m, p in problems.items():
        md.append(f"**{m} was put back as it was:** {'; '.join(p[:5])}\n")
    for r in kept:
        md.append(f"## `{r['name']}`\n\n{NOTE[r['way']].format(k=len(r['uses']))[0].upper() + NOTE[r['way']].format(k=len(r['uses']))[1:]}. "
                  f"{abs(r['saved'])} characters {'less' if r['saved'] >= 0 else 'more'}.\n")
        if r.get("second"):
            md.append("The proof of the other statement gives this lemma. It does not follow from the one before, and that one not from it.\n")
        md.append(f"```lean\n{r['text'].rstrip() or '-- there already: ' + r['statement']}\n```\n")
        md += [f"* {c['place']}: `{' '.join(c['text'].split())}`" for c in r["calls"]] + [f"* not used in {c['place']}: {' '.join(c['why'].split())[:200]}" for c in r["missed"]] + [""]
    md.append("## Left out\n")
    md += [f"* {r['way']}: `{' '.join(r['statement'].split())[:200]}` ({', '.join(r['uses'])}): {r['result'].removeprefix('left out: ')}" for r in report if not r.get("name")]
    open(os.path.join(pr.out, "report.md"), "w").write("\n".join(md) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--project", default=".")
    ap.add_argument("--exe", default=os.path.join(REPO, ".lake/build/bin/paclib"))
    ap.add_argument("--out", required=True)
    ap.add_argument("--ways", default="same,near,inside")
    ap.add_argument("--short", action="store_true", help="also repeats with short proofs")
    ap.add_argument("--seconds", type=int, default=90, help="for finding near repeats, and those inside a proof, in each file")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--source-root", action="append", default=[], help="a folder with sources, besides the project and the srcDir of its libraries")
    ap.add_argument("--opt", action="append", default=[], help="an option for Lean, as in --opt=-DautoImplicit=false")
    ap.add_argument("--write", action="store_true", help="change the files of the project")
    ap.add_argument("what", nargs="+")
    a = ap.parse_args()
    ways = a.ways.split(",")
    if set(ways) - {"same", "near", "inside"}:
        sys.exit("--ways takes same, near and inside")
    pr = Project(a)
    mods = []
    for w in a.what:
        p = os.path.join(pr.dir, w) if not os.path.exists(w) else os.path.abspath(w)
        if os.path.isdir(p):
            mods += [pr.module(x) for x in sorted(glob.glob(f"{p}/**/*.lean", recursive=True))]
        elif os.path.exists(p):
            mods.append(pr.module(p))
        elif pr.source(w):
            mods.append(w)
        else:
            sys.exit(f"{w} is not a file, a folder or a module of the project")
    mods = list(dict.fromkeys(mods))
    # a file comes after those that it imports
    mods.sort(key=lambda m: len(pr.imports(m) & set(mods)))
    shutil.rmtree(pr.work, ignore_errors=True)
    for m in mods:
        os.makedirs(os.path.dirname(pr.copy(m)), exist_ok=True)
        shutil.copyfile(pr.source(m), pr.copy(m))
    report, problems, t0 = [], {}, time.time()
    pr.every = len(mods) > 1
    unread = {}

    def content(m):
        try:
            return pr.find(m)[1]["content"]
        except RuntimeError as e:
            unread[m] = str(e)
    with ThreadPoolExecutor(a.jobs) as ex:
        before = dict(zip(mods, ex.map(content, mods)))
    for m in unread:
        print(f"{m} cannot be read and is left out: {' '.join(unread[m].split())[:300]}", flush=True)
    mods = [m for m in mods if m not in unread]
    if "same" in ways and len(mods) > 1:
        pass_same(pr, mods, a.short, a.jobs, report, across=True)
        pr.every = False
        print(f"repeats of several files: {time.time() - t0:.0f} s", flush=True)

    # a general lemma first: it takes the place of several that are only the same up to renaming
    def one(m):
        rs = []
        try:
            kinds(m, rs)
        except RuntimeError as e:
            problems[m] = [str(e)[:600]]
        return rs

    def kinds(m, rs):
        for w in ("near", "same", "inside"):
            if w == "same" and w in ways:
                pass_same(pr, [m], a.short, 1, rs)
            elif w in ways:
                pass_one(pr, m, w, rs)
    with ThreadPoolExecutor(a.jobs) as ex:
        for m, rs in zip(mods, ex.map(one, mods)):
            report += rs
            print(f"{m}: {time.time() - t0:.0f} s", flush=True)
    with ThreadPoolExecutor(a.jobs) as ex:
        for m, bad in zip(mods, ex.map(lambda m: check(pr, m, before[m]), mods)):
            if bad:
                problems.setdefault(m, bad)
    for m in mods:
        # a file can call a lemma of one that it imports
        if m in problems or pr.imports(m) & set(problems):
            problems.setdefault(m, ["it imports one that was put back"])
            shutil.copyfile(pr.source(m), pr.copy(m))
    for m in mods:
        src, new = pr.source(m), pr.copy(m)
        rel = os.path.relpath(src, pr.dir)
        o, n = (open(x, encoding="utf-8").read().splitlines(keepends=True) for x in (src, new))
        patch = os.path.join(pr.out, f"{m}.patch")
        if o != n:
            open(patch, "w").writelines(difflib.unified_diff(o, n, fromfile=f"a/{rel}", tofile=f"b/{rel}"))
            if a.write:
                shutil.copyfile(new, src)
        elif os.path.exists(patch):
            os.remove(patch)
    for r in report:
        if r.get("name") and any(u.split(":")[0] in problems for u in r["uses"]):
            del r["name"]
            r["result"] = "left out: a file with it was put back"
    write_report(pr, mods, report, problems)
    for m, p in problems.items():
        print(f"{m} was put back: {'; '.join(p[:5])}")
    kept = [r for r in report if r.get("name")]
    print(f"{len(report)} repeats, {sum(r['result'] == 'lemma' for r in kept)} new lemmas, {sum(len(r['calls']) for r in kept)} calls; see {pr.out}/report.md")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
