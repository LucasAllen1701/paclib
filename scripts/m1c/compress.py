#!/usr/bin/env python3
"""M1c: compression at the tactic level.

Reads DATA/MODULE.tactics.jsonl (written by `lake exe paclib tactics`), finds recurring tactic
text across proofs, and turns each candidate into a Lean macro in the learned library
(`Paclib/Learned/Tactics.lean`). Three kinds of candidate:

* **sequence**: a run of consecutive tactics in one tactic block. Identifiers that are not global
  constants (hypotheses, bound variables, pattern names) may become `ident` parameters; with
  `--generic` global constants may as well.
* **simp set**: a set of lemmas that recurs inside the lemma lists of `simp`/`simp only` calls.
  The macro takes the rest of the list and the location as arguments.
* **rw prefix**: a chain of rewrite rules that recurs at the start of `rw [...]` calls. The macro
  takes the remaining rules and the location.

Candidates are chosen greedily by the characters they save (MDL: the saving over all uses must
exceed the size of the macro's declaration, and at least two proofs must use it). Then:

1. the library is compiled; macros that do not compile are dropped;
2. every corpus file is copied with its proofs rewritten and `import Paclib.Learned.Tactics`
   added, and compiled with `lean`; a theorem with an error gets its original proof back;
3. candidates that no longer pay for themselves are dropped and their uses reverted;

and the loop repeats until nothing changes. The final rewritten files all compile.

Sizes are characters of proof text with comments removed and whitespace runs collapsed (SPEC §5.1).
"""
import argparse, collections, heapq, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(__file__))
import imports as impgraph  # noqa: E402

LEARNED_MOD = "Paclib.Learned.Tactics"
LEARNED_FILE = "Paclib/Learned/Tactics.lean"
CORPUS = "scripts/m1c/corpus.txt"
LIB_IMPORTS = ["Mathlib.Tactic.Common", "Mathlib.Tactic.SimpRw", "Mathlib.Tactic.GCongr",
               "Mathlib.Tactic.Tauto", "Mathlib.Tactic.Contrapose", "Mathlib.Tactic.Push",
               "Mathlib.Tactic.ByContra", "Mathlib.Tactic.Use", "Mathlib.Tactic.Lift"]

# ---------------------------------------------------------------------------------------------
# sizes

COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
WS = re.compile(r"\s+")


def size(text):
    return len(WS.sub(" ", COMMENT.sub(" ", text)).strip())


def collapse(text):
    return WS.sub(" ", text).strip()

# ---------------------------------------------------------------------------------------------
# corpus


class Thm:
    __slots__ = ("idx", "name", "module", "start", "stop", "toks", "seqs", "simp_used", "rw_used",
                 "text", "src_size")


class File:
    def __init__(self, module):
        self.module = module
        self.path = impgraph.source(module)
        self.src = open(self.path, "rb").read()
        self.thms = []


def tok_key(t):
    start, stop, text, ident, const = t
    if not ident:
        return ("A", text)
    if const is None:
        return ("L", text)
    # macros are textual (unhygienic), so the same text is the same abstraction even where it
    # resolves to different constants; the resolved name is kept in `const_key` for reporting
    return ("C", text)


def const_key(t):
    start, stop, text, ident, const = t
    raw = text.split(".")
    cc = const.split(".")
    k = len(raw)
    while k > 0 and raw[:k] != cc[len(cc) - k:]:
        k -= 1
    fields = raw[k:] if k > 0 else raw[1:]
    return ("C", ".".join([const] + fields))


def load(data, modules):
    files, thms = [], []
    for m in modules:
        f = File(m)
        p = os.path.join(data, f"{m}.tactics.jsonl")
        for line in open(p, encoding="utf-8"):
            r = json.loads(line)
            t = Thm()
            t.idx = len(thms)
            t.name, t.module = r["name"], m
            t.start, t.stop = r["start"], r["stop"]
            t.toks = [k for k in r["toks"] if k[1] > k[0]]   # drop zero-width (synthetic) tokens
            t.seqs = r["seqs"]
            t.simp_used = r["simpUsed"]
            t.rw_used = r["rwUsed"]
            t.text = f.src[t.start:t.stop].decode("utf-8")
            t.src_size = size(t.text)
            f.thms.append(t)
            thms.append(t)
        files.append(f)
    return files, thms

# ---------------------------------------------------------------------------------------------
# candidates

SUB = "₀₁₂₃₄₅₆₇₈₉"


def pname(i):
    return "x" + "".join(SUB[int(c)] for c in str(i + 1))


class Occ:
    """One use of a candidate: replace bytes [start, stop) of the theorem's file by `call`."""
    __slots__ = ("thm", "start", "stop", "call", "saving")

    def __init__(self, thm, start, stop, call, before_text):
        self.thm, self.start, self.stop, self.call = thm, start, stop, call
        self.saving = size(before_text) - size(call)


class Cand:
    __slots__ = ("key", "kind", "occs", "rep", "name", "decl", "decl_size", "info")

    def __init__(self, key, kind):
        self.key, self.kind, self.occs, self.rep = key, kind, [], None
        self.name = self.decl = None
        self.decl_size = 0
        self.info = {}


def tokens_in(t, s, e):
    return [k for k in t.toks if k[0] >= s and k[1] <= e]


def bslice(f, s, e):
    return f.src[s:e].decode("utf-8")


def sequence_candidates(files, max_len, generic, max_arity):
    cands = {}
    for f in files:
        for t in f.thms:
            for seq in t.seqs:
                n = len(seq)
                for i in range(n):
                    for j in range(i, min(n, i + max_len)):
                        s, e = seq[i][0], seq[j][1]
                        text = bslice(f, s, e)
                        if "--" in text or "/-" in text:
                            break
                        toks = tokens_in(t, s, e)
                        if not toks:
                            continue
                        keys = [tok_key(k) for k in toks]
                        modes = ["local"] + (["generic"] if generic else [])
                        seen = set()
                        for mode in modes:
                            holes, pat, params = {}, [], []
                            for k, key in zip(toks, keys):
                                if key[0] == "L" or (mode == "generic" and key[0] == "C"):
                                    if key not in holes:
                                        holes[key] = len(holes)
                                        params.append(k)
                                    pat.append(("H", holes[key]))
                                else:
                                    pat.append(key)
                            if len(holes) > max_arity:
                                continue
                            if i == j and not any(p[0] == "C" for p in pat):
                                # one tactic with no constant: only renames a tactic (SPEC §5.1)
                                continue
                            ck = ("seq", tuple(pat), len(holes))
                            if ck in seen:
                                continue
                            seen.add(ck)
                            c = cands.get(ck)
                            if c is None:
                                c = cands[ck] = Cand(ck, "seq")
                                c.rep = (t, s, e, toks, holes, keys)
                            args = [p[2] for p in params]
                            c.occs.append((t, s, e, args, text))
    return cands


def split_list(toks, open_i):
    """Items of a bracketed list starting at toks[open_i] == '['; returns (items, close index)."""
    depth, items, cur = 0, [], []
    for i in range(open_i, len(toks)):
        x = toks[i]
        tx = x[2] if not x[3] else None
        if tx in ("[", "(", "⟨", "{"):
            depth += 1
            if depth == 1:
                continue
        elif tx in ("]", ")", "⟩", "}"):
            depth -= 1
            if depth == 0:
                if cur:
                    items.append(cur)
                return items, i
        elif tx == "," and depth == 1:
            items.append(cur)
            cur = []
            continue
        cur.append(x)
    return None, None


def item_text(f, item):
    return bslice(f, item[0][0], item[-1][1])


def call_parts(f, t, s, e, heads):
    """Parse `head [items] rest` for a tactic at [s, e). Returns (head, items, rest text) or None."""
    toks = tokens_in(t, s, e)
    if not toks:
        return None
    h = 0
    words = []
    while h < len(toks) and not toks[h][3] and toks[h][2] != "[":
        words.append(toks[h][2])
        h += 1
    head = " ".join(words)
    if head not in heads or h >= len(toks):
        return None
    items, close = split_list(toks, h)
    if not items:
        return None
    rest = bslice(f, toks[close][1], e).strip() if close + 1 < len(toks) else ""
    if rest and not rest.startswith("at "):
        return None
    return head, items, rest


SIMP_HEADS = {"simp", "simp only", "simp_all", "simp_all only", "dsimp only", "simp_rw"}
RW_HEADS = {"rw", "rwa", "rewrite"}


def simp_rw_candidates(files, max_set):
    import itertools
    simp_c, rw_c = {}, {}
    for f in files:
        for t in f.thms:
            for seq in t.seqs:
                for (s, e, kind) in seq:
                    p = call_parts(f, t, s, e, SIMP_HEADS | RW_HEADS)
                    if p is None:
                        continue
                    head, items, rest = p
                    keys = [tuple(tok_key(k) for k in it) for it in items]
                    if any(k[0] == "L" for it in keys for k in it):
                        # hypotheses stay at the use site; only constants go into a set
                        pass
                    if head in RW_HEADS:
                        for m in range(2, len(items) + 1):
                            pre = tuple(keys[:m])
                            if any(k[0] == "L" for it in pre for k in it):
                                break
                            ck = ("rw", head, pre)
                            c = rw_c.get(ck) or rw_c.setdefault(ck, Cand(ck, "rw"))
                            if c.rep is None:
                                c.rep = (f, items[:m])
                            c.occs.append((t, s, e, (items, m, rest, head), bslice(f, s, e)))
                    elif head != "simp_rw":
                        const_idx = [i for i, it in enumerate(keys) if all(k[0] != "L" for k in it)]
                        if len(const_idx) < 2:
                            continue
                        subsets = set()
                        n = len(const_idx)
                        for r in range(2, min(n, max_set) + 1):
                            if n > 12 and r > 2:
                                break
                            for comb in itertools.combinations(const_idx, r):
                                subsets.add(comb)
                        subsets.add(tuple(const_idx))
                        for comb in subsets:
                            ck = ("simp", head, frozenset(keys[i] for i in comb))
                            c = simp_c.get(ck) or simp_c.setdefault(ck, Cand(ck, "simp"))
                            if c.rep is None:
                                c.rep = (f, [items[i] for i in comb])
                            c.occs.append((t, s, e, (items, set(comb), rest, head), bslice(f, s, e)))
    return simp_c, rw_c

# ---------------------------------------------------------------------------------------------
# naming and declarations


def slug(s, n=14):
    s = re.sub(r"[^A-Za-z0-9_]", "_", s)
    s = re.sub(r"_+", "_", s).strip("_")
    return s[:n].rstrip("_")


NAME_LEN = None   # --name-len: hypothetical fixed-length names (selection bound only)


def name_for(c, used):
    if NAME_LEN:
        i = len(used)
        # "§" plus base-26 digits: --name-len 3 gives 676 distinct names
        name = "§" + "".join("abcdefghijklmnopqrstuvwxyz"[(i // 26 ** k) % 26]
                             for k in range(NAME_LEN - 1))
        if i >= 26 ** (NAME_LEN - 1):   # only when naming rejected candidates for the report
            name += str(i)
        used.add(name)
        return name
    if c.kind == "seq":
        pat = c.key[1]
        first = pat[0][1] if pat[0][0] == "A" else "t"
        consts = [k[1].split(".")[-1] for k in pat if k[0] == "C"]
        base = "pac_" + slug(first, 8) + ("_" + slug(consts[0]) if consts else "")
    else:
        head = c.key[1].split()[0]
        names = sorted(k[0][1].split(".")[-1] for k in c.key[2]) if c.kind == "simp" else \
            [k[0][1].split(".")[-1] for k in c.key[2]]
        base = "pac_" + slug(head, 8) + "_" + slug(names[0] if names else "set")
    name, i = base, 2
    while name in used:
        name, i = f"{base}{i}", i + 1
    used.add(name)
    return name


def indent_body(text, col):
    lines = text.split("\n")
    out = [lines[0]]
    for ln in lines[1:]:
        strip = len(ln) - len(ln.lstrip(" "))
        out.append(ln[min(strip, col):])
    return out


def seq_decl(c, files_by_mod):
    t, s, e, toks, holes, keys = c.rep
    f = files_by_mod[t.module]
    # substitute holes, from the right
    text = f.src[s:e]
    subst = []
    for k, key in zip(toks, keys):
        if key in holes:
            subst.append((k[0], k[1], holes[key]))
    # a token can be recorded twice (e.g. inside `{a, b}` set notation): substitute each span once
    for (a, b, i) in sorted(set(subst), reverse=True):
        rel_a, rel_b = a - s, b - s
        nxt = text[rel_b:rel_b + 1]
        if c.info.get("form") == "raw":
            ref = f"$(⟨{pname(i)}.raw⟩)"
        elif c.info.get("form") == "typed":
            ref = f"${pname(i)}:ident"
        else:
            ref = f"$({pname(i)})" if nxt == b"." else f"${pname(i)}"
        text = text[:rel_a] + ref.encode() + text[rel_b:]
    body = text.decode("utf-8")
    line_start = f.src.rfind(b"\n", 0, s) + 1
    col = len(f.src[line_start:s].decode("utf-8"))
    lines = indent_body(body, col)
    params = "".join(f" {pname(i)}:ident" for i in range(c.key[2]))
    multi = len(lines) > 1 or any(";" == k[2] for k in toks if not k[3])
    if len(lines) == 1:
        inner = f"({lines[0]})" if multi else lines[0]
        return f'macro "{c.name}"{params} : tactic => `(tactic| {inner})'
    body = "\n".join("    " + ln if ln else ln for ln in lines)
    return f'macro "{c.name}"{params} : tactic => `(tactic| (\n{body}))'


def list_decl(c):
    f, items = c.rep
    head = c.key[1]
    if c.kind == "simp":
        items = sorted(items, key=lambda it: item_text(f, it))
        arg = "(Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma)"
        if head == "simp_all" or head == "simp_all only":
            arg = "(Lean.Parser.Tactic.simpErase <|> Lean.Parser.Tactic.simpLemma)"
    else:
        arg = "Lean.Parser.Tactic.rwRule"
    lst = ", ".join(item_text(f, it) for it in items)
    loc = " $[$loc]?" if not head.startswith("simp_all") else ""
    locsyn = " (Lean.Parser.Tactic.location)?" if not head.startswith("simp_all") else ""
    return (f'syntax "{c.name}" (" [" {arg},* "]")?{locsyn} : tactic\n'
            f'macro_rules\n'
            f'  | `(tactic| {c.name} $[[$xs,*]]?{loc}) =>\n'
            f'    `(tactic| {head} [{lst}, $(xs.getD ⟨#[]⟩),*]{loc})')

# ---------------------------------------------------------------------------------------------
# occurrences and selection


def occ_for(c, raw):
    t, s, e, extra, text = raw
    if c.kind == "seq":
        call = c.name + "".join(" " + a for a in extra)
        return Occ(t, s, e, call, text)
    items, chosen, rest, head = extra
    f = None
    if c.kind == "rw":
        restitems = items[chosen:]
    else:
        restitems = [it for i, it in enumerate(items) if i not in chosen]
    return (t, s, e, restitems, rest)


class Selector:
    def __init__(self, files, cands, blocked, min_uses=2):
        self.files = files
        self.by_mod = {f.module: f for f in files}
        self.cands = cands
        self.blocked = blocked      # set of (cand key, thm idx, start)
        self.min_uses = min_uses
        self.taken = collections.defaultdict(list)   # thm idx -> [(s, e)]

    def make_occ(self, c, raw):
        t, s, e, extra, text = raw
        if c.kind == "seq":
            call = c.name + "".join(" " + a for a in extra)
            return Occ(t, s, e, call, text)
        items, chosen, rest, head = extra
        f = self.by_mod[t.module]
        if c.kind == "rw":
            restitems = items[chosen:]
        else:
            restitems = [it for i, it in enumerate(items) if i not in chosen]
        call = c.name
        if restitems:
            call += " [" + ", ".join(item_text(f, it) for it in restitems) + "]"
        if rest:
            call += " " + collapse(rest)
        return Occ(t, s, e, call, text)

    def free(self, t, s, e):
        return all(e <= a or s >= b for (a, b) in self.taken[t.idx])

    def evaluate(self, c):
        occs, mine = [], collections.defaultdict(list)
        for raw in c.occs:
            t, s, e = raw[0], raw[1], raw[2]
            if (c.key, t.idx, s) in self.blocked:
                continue
            if not self.free(t, s, e):
                continue
            if any(not (e <= a or s >= b) for (a, b) in mine[t.idx]):
                continue
            o = self.make_occ(c, raw)
            if o.saving <= 0:
                continue
            mine[t.idx].append((s, e))
            occs.append(o)
        proofs = len({o.thm.idx for o in occs})
        gain = sum(o.saving for o in occs) - c.decl_size
        return gain, proofs, occs

    def run(self, decl_of, log=None):
        heap = []
        for c in self.cands.values():
            if len({raw[0].idx for raw in c.occs}) < self.min_uses:
                continue
            # upper bound on the gain, before declarations are written
            ub = sum(size(raw[4]) for raw in c.occs)
            heap.append((-ub, id(c), c, False))
        heapq.heapify(heap)
        chosen = []
        while heap:
            negg, _, c, exact = heapq.heappop(heap)
            if not exact:
                if c.decl is None:
                    decl_of(c)
                gain, proofs, occs = self.evaluate(c)
                if gain > 0 and proofs >= self.min_uses:
                    heapq.heappush(heap, (-gain, id(c), c, True))
                else:
                    c.name = None
                    c.decl = None
                continue
            gain, proofs, occs = self.evaluate(c)
            if gain <= 0 or proofs < self.min_uses:
                continue
            if heap and -heap[0][0] > gain:
                heapq.heappush(heap, (-gain, id(c), c, True))
                continue
            for o in occs:
                self.taken[o.thm.idx].append((o.start, o.stop))
            chosen.append((c, occs, gain))
            if log:
                log(f"  + {c.name}: {len(occs)} uses in {proofs} proofs, saves {gain}")
        return chosen

# ---------------------------------------------------------------------------------------------
# Lean


def library_text(chosen, stats=None):
    out = ["module", ""]
    out += [f"public import {m}" for m in LIB_IMPORTS]
    out += ["", "/-!", "# Learned tactic library (M1c)", "",
            "Generated by `scripts/m1c/compress.py` from the tactic scripts of the corpus in",
            f"`{CORPUS}`; do not edit by hand. Each macro is a recurring piece of tactic",
            "text. Every proof rewritten with these macros compiles (see docs/M1c.md). The macros are",
            "unhygienic, so they behave exactly like the text they stand for, with names resolved at",
            "the use site.", "-/", "", "set_option hygiene false", ""]
    for c, occs, gain in chosen:
        if stats and c.name in stats:
            st = stats[c.name]
            out.append(f"/-- Used {st['uses']} times in {st['proofs']} proofs in {st['files']} files; "
                       f"saves {st['saved']} characters. -/")
        out.append(c.decl)
        out.append("")
    return "\n".join(out)


def run(cmd, cwd=None, timeout=None):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr


ERR = re.compile(r"^(.*?):(\d+):(\d+): error", re.M)


def line_col_to_byte(data, line, col):
    lines = data.split(b"\n")
    off = sum(len(l) + 1 for l in lines[:line - 1])
    return off + len(lines[line - 1].decode("utf-8", "replace")[:col].encode("utf-8"))


def check_library(chosen, path):
    """Compile the library alone; return names of macros whose declaration fails."""
    text = library_text(chosen)
    open(path, "w").write(text)
    code, out = run(["lake", "env", "lean", path])
    bad = set()
    if code == 0:
        return bad, out
    data = text.encode()
    # map error lines to declarations
    starts = []
    for c, _, _ in chosen:
        i = data.find(c.decl.encode())
        starts.append((data[:i].count(b"\n") + 1, c.name))
    for m in ERR.finditer(out):
        line = int(m.group(2))
        owner = None
        for (l, n) in starts:
            if l <= line:
                owner = n
        if owner is None:
            return None, out
        bad.add(owner)
    return bad, out


IMPORT_LINE = re.compile(rb"^(public |meta )*import ", re.M)
MODULE_LINE = re.compile(rb"^module\s*$", re.M)


def header_end_of(src):
    """Where to insert an import: after the last import of the header, else after `module`."""
    header_end = 0
    for m in IMPORT_LINE.finditer(src):
        if src[:m.start()].count(b"\n/-!") == 0 and src.find(b"\n", m.start()) > header_end:
            header_end = src.find(b"\n", m.start()) + 1
    if header_end == 0:
        m = MODULE_LINE.search(src)
        if m and src[:m.start()].count(b"\n/-!") == 0:
            header_end = src.find(b"\n", m.start()) + 1
    return header_end


def rewritten(f, edits, with_import=True):
    """Apply edits (list of Occ) to the file; returns (bytes, {thm idx: (new start, new stop)})."""
    src = f.src
    header_end = header_end_of(src)
    ins = f"import {LEARNED_MOD}\n".encode() if with_import else b""
    edits = sorted(edits, key=lambda o: o.start)
    pieces, pos, delta = [], 0, 0
    points = []  # (old offset, new offset) for theorem boundaries
    out = bytearray()
    shift = []   # (old offset, cumulative delta after it)
    for o in edits:
        pass
    # header insertion
    out += src[:header_end] + ins
    pos = header_end
    for o in edits:
        out += src[pos:o.start]
        new_s = len(out)
        out += o.call.encode()
        shift.append((o.start, o.stop, new_s, len(out)))
        pos = o.stop
    out += src[pos:]

    def newoff(x):
        d = len(ins)
        for (a, b, ns, ne) in shift:
            if b <= x:
                d = ne - b
            elif a <= x:
                return ns
        return x + d
    spans = {t.idx: (newoff(t.start), newoff(t.stop)) for t in f.thms}
    return bytes(out), spans


# extra `lean` arguments for compiling corpus files, e.g. a corpus's lakefile options (M1d)
LEAN_ARGS = os.environ.get("LEAN_ARGS", "").split()


def compile_file(path):
    t0 = time.time()
    code, out = run(["lake", "env", "lean", *LEAN_ARGS, path], timeout=3600)
    return code, out, time.time() - t0

# ---------------------------------------------------------------------------------------------


def main():
    global NAME_LEN, LEARNED_MOD, CORPUS
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default="data/m1c")
    ap.add_argument("--work", default=".lake/m1c")
    ap.add_argument("--corpus", default="scripts/m1c/corpus.txt")
    ap.add_argument("--out", default="data/m1c/compress.json")
    ap.add_argument("--learned", default=LEARNED_FILE)
    ap.add_argument("--learned-module", default="Paclib.Learned.Tactics",
                    help="module name of --learned (the rewritten files import it)")
    ap.add_argument("--edits", default="scripts/m1c/edits.json")
    ap.add_argument("--max-len", type=int, default=6)
    ap.add_argument("--max-arity", type=int, default=3)
    ap.add_argument("--max-set", type=int, default=4)
    ap.add_argument("--generic", action="store_true", help="also abstract over global constants")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--rounds", type=int, default=6)
    ap.add_argument("--dry", action="store_true", help="select only; do not compile")
    ap.add_argument("--name-len", type=int, default=None,
                    help="(with --dry) pretend every macro name has this many characters")
    args = ap.parse_args()

    NAME_LEN = args.name_len
    LEARNED_MOD = args.learned_module
    CORPUS = args.corpus
    modules = open(args.corpus).read().split()
    files, thms = load(args.data, modules)
    by_mod = {f.module: f for f in files}
    log = lambda s: print(s, flush=True)
    log(f"corpus: {len(files)} files, {len(thms)} theorems, "
        f"{sum(t.src_size for t in thms)} characters of proof")

    seq_c = sequence_candidates(files, args.max_len, args.generic, args.max_arity)
    simp_c, rw_c = simp_rw_candidates(files, args.max_set)
    cands = {**seq_c, **simp_c, **rw_c}
    log(f"candidates: {len(seq_c)} sequences, {len(simp_c)} simp sets, {len(rw_c)} rw prefixes")

    used_names = set()

    def decl_of(c):
        c.name = name_for(c, used_names)
        c.decl = seq_decl(c, by_mod) if c.kind == "seq" else list_decl(c)
        c.decl_size = size(c.decl)

    blocked = set()
    banned = {}            # cand key -> reason
    fail_log = []          # rewritten proofs that did not compile
    work = args.work
    os.makedirs(work, exist_ok=True)
    history = []
    compiled_ok = {}       # module -> bytes that compiled
    baseline = {}
    for rnd in range(1, args.rounds + 1):
        # select, then compile the library; a macro that does not compile is retried with
        # kind-agnostic antiquotations, then banned, and the selection is redone
        while True:
            used_names.clear()
            for c in cands.values():
                c.name = c.decl = None
            live = {k: c for k, c in cands.items() if k not in banned}
            sel = Selector(files, live, blocked)
            chosen = sel.run(decl_of)
            log(f"round {rnd}: {len(chosen)} candidates, estimated saving "
                f"{sum(g for _, _, g in chosen)}")
            if args.dry:
                break
            bad, out = check_library(chosen, args.learned)
            if bad is None:
                log(out)
                raise SystemExit("library has an error outside any macro")
            if not bad:
                break
            for c, _, _ in chosen:
                if c.name in bad:
                    # antiquotation ladder: `$x`, then `$x:ident` (an identifier in a slot that
                    # holds a term, e.g. a `cases` target), then the kind-agnostic `$(⟨x.raw⟩)`
                    form = c.info.get("form")
                    if c.kind == "seq" and c.key[2] > 0 and form != "raw":
                        c.info["form"] = "typed" if form is None else "raw"
                    else:
                        banned[c.key] = "macro does not compile"
            log(f"  {len(bad)} macros do not compile: {sorted(bad)[:8]}")
        if args.dry:
            break
        code, out = run(["lake", "build", LEARNED_MOD])
        if code != 0:
            log(out[-3000:])
            raise SystemExit(f"lake build {LEARNED_MOD} failed")
        # 2. rewrite and compile every file with edits
        edits = collections.defaultdict(list)
        owner = {}
        for c, occs, _ in chosen:
            for o in occs:
                edits[o.thm.module].append(o)
                owner[id(o)] = c
        jobs = []
        for f in files:
            data, spans = rewritten(f, edits[f.module])
            if not edits[f.module] and f.module in baseline:
                continue
            if compiled_ok.get(f.module) == data:
                continue
            p = os.path.join(work, f.module.replace(".", "/") + ".lean")
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "wb").write(data)
            jobs.append((f, p, data, spans))
        log(f"round {rnd}: compiling {len(jobs)} files")
        failures = 0
        with ThreadPoolExecutor(args.jobs) as ex:
            results = list(ex.map(lambda j: (j, compile_file(j[1])), jobs))
        for (f, p, data, spans), (code, out, secs) in results:
            if f.module not in baseline:
                baseline[f.module] = secs
            errs = [m for m in ERR.finditer(out) if os.path.abspath(m.group(1)) == os.path.abspath(p)]
            if code == 0 and not errs:
                compiled_ok[f.module] = data
                continue
            bad_thms = set()
            for m in errs:
                off = line_col_to_byte(data, int(m.group(2)), int(m.group(3)))
                own = None
                for t in f.thms:
                    s, e = spans[t.idx]
                    if s <= off <= e:
                        own = t
                if own is None:
                    # error outside a proof (e.g. in a statement elaborated after a broken proof):
                    # blame the nearest edited theorem before it
                    cands_before = [t for t in f.thms if spans[t.idx][0] <= off and
                                    any(o.thm is t for o in edits[f.module])]
                    own = cands_before[-1] if cands_before else None
                if own is None:
                    if not edits[f.module]:
                        log(f"  baseline failure in {f.module}:\n{out[:2000]}")
                        raise SystemExit("an unmodified file does not compile")
                    for o in edits[f.module]:
                        blocked.add((owner[id(o)].key, o.thm.idx, o.start))
                    log(f"  {f.module}: error outside any proof; all edits reverted\n{out[:600]}")
                    break
                if own.idx not in bad_thms:
                    msg = out[m.start():].split("\n", 1)[0]
                    msg = out[m.end():].split("\n" + p, 1)[0].strip()[:600]
                    fail_log.append({"round": rnd, "module": f.module, "theorem": own.name,
                                     "macros": sorted({owner[id(o)].name for o in edits[f.module]
                                                       if o.thm is own}),
                                     "error": msg})
                bad_thms.add(own.idx)
            for o in edits[f.module]:
                if o.thm.idx in bad_thms:
                    blocked.add((owner[id(o)].key, o.thm.idx, o.start))
            failures += len(bad_thms)
        log(f"round {rnd}: {failures} rewritten proofs failed to compile and are reverted")
        history.append({"round": rnd, "candidates": len(chosen), "failedProofs": failures,
                        "compiledFiles": len(jobs)})
        if failures == 0:
            break
    else:
        if not args.dry:
            raise SystemExit("did not converge")

    # final numbers ---------------------------------------------------------------------------
    stats = {}
    occ_by_thm = collections.defaultdict(list)
    for c, occs, gain in chosen:
        mods = {o.thm.module for o in occs}
        stats[c.name] = {"uses": len(occs), "proofs": len({o.thm.idx for o in occs}),
                         "files": len(mods), "saved": sum(o.saving for o in occs),
                         "declSize": c.decl_size, "net": gain}
        for o in occs:
            occ_by_thm[o.thm.idx].append(o)
    if not args.dry:
        open(args.learned, "w").write(library_text(chosen, stats))
    per_file = []
    for f in files:
        before = sum(t.src_size for t in f.thms)
        after = 0
        for t in f.thms:
            os_ = sorted(occ_by_thm[t.idx], key=lambda o: o.start)
            txt, pos = b"", t.start
            for o in os_:
                txt += f.src[pos:o.start] + o.call.encode()
                pos = o.stop
            txt += f.src[pos:t.stop]
            after += size(txt.decode("utf-8"))
        per_file.append({"module": f.module, "theorems": len(f.thms),
                         "rewritten": len({t.idx for t in f.thms if occ_by_thm[t.idx]}),
                         "before": before, "after": after,
                         "compileSeconds": round(baseline.get(f.module, 0), 1)})
    lib = sum(c.decl_size for c, _, _ in chosen)
    before = sum(x["before"] for x in per_file)
    after = sum(x["after"] for x in per_file)
    abstractions = []
    for c, occs, gain in chosen:
        st = stats[c.name]
        ex = []
        for o in occs[:3]:
            f = by_mod[o.thm.module]
            ex.append({"theorem": o.thm.name, "module": o.thm.module,
                       "before": bslice(f, o.start, o.stop), "after": o.call})
        abstractions.append({"name": c.name, "kind": c.kind, "decl": c.decl, **st,
                             "theorems": sorted({o.thm.name for o in occs}),
                             "examples": ex})
    edits_out = [{"module": o.thm.module, "theorem": o.thm.name, "start": o.start,
                  "stop": o.stop, "before": bslice(by_mod[o.thm.module], o.start, o.stop),
                  "call": o.call, "abstraction": c.name}
                 for c, occs, _ in chosen for o in occs]
    # strongest candidates that were not kept, each evaluated on its own (empty library)
    chosen_keys = {c.key for c, _, _ in chosen}
    rej = []
    fresh = Selector(files, {}, blocked)
    for c in cands.values():
        if c.key in chosen_keys or len({raw[0].idx for raw in c.occs}) < 2:
            continue
        if c.decl is None:
            decl_of(c)
        gain, proofs, occs = fresh.evaluate(c)
        gross = sum(o.saving for o in occs)
        if proofs < 2 and gross <= 0:
            continue
        why = banned.get(c.key) or ("the call is not shorter than the text" if gross <= 0 else
               "used in fewer than 2 proofs" if proofs < 2 else
               "saves less than its declaration costs" if gain <= 0 else
               "its uses overlap a kept abstraction, or failed to compile")
        rej.append({"name": c.name, "kind": c.kind, "decl": c.decl, "declSize": c.decl_size,
                    "uses": len(occs), "proofs": proofs,
                    "files": len({o.thm.module for o in occs}), "gross": gross, "net": gain,
                    "rawUses": len(c.occs), "text": collapse(c.occs[0][4])[:200], "why": why})
    rej.sort(key=lambda r: -r["gross"])
    # trace-level statistics: what simp calls actually used, and rw chains
    used_sets = collections.Counter()
    used_lemmas = collections.Counter()
    for t in thms:
        for _, ls in t.simp_used:
            used_sets[tuple(sorted(ls))] += 1
            used_lemmas.update(set(ls))
    rw_chains = collections.Counter(tuple(cs) for t in thms for _, cs in t.rw_used if len(cs) >= 2)
    result = {
        "theorems": len(thms), "files": len(files), "before": before, "afterProofs": after,
        "library": lib, "after": after + lib, "abstractions": abstractions, "files_": per_file,
        "rounds": history, "topRejected": rej[:40], "compileFailures": fail_log, "banned": {str(k): v for k, v in banned.items()},
        "blockedUses": len(blocked),
        "simpCalls": sum(len(t.simp_used) for t in thms),
        "topSimpUsedSets": [[list(k), v] for k, v in used_sets.most_common(30)],
        "topSimpUsedLemmas": used_lemmas.most_common(40),
        "topRwChains": [[list(k), v] for k, v in rw_chains.most_common(30)],
    }
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    json.dump(result, open(args.out, "w"), indent=1, ensure_ascii=False)
    if not args.dry:
        edits_out.sort(key=lambda e: (e["module"], e["start"]))
        json.dump(edits_out, open(args.edits, "w"), indent=0, ensure_ascii=False)
    log(f"total: {before} -> {after} proofs + {lib} library = {after + lib} "
        f"({100 * (after + lib - before) / before:+.2f}%), {len(chosen)} abstractions")


if __name__ == "__main__":
    main()
