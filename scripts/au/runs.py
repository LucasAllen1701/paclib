#!/usr/bin/env python3
"""A2: repeated runs of tactics merged into lemmas (docs/A1.md §8).

A repeated run of tactics that the flagger finds (a sequence group) is often not a unit of the
antiunifier: it is part of a theorem's final lines, or of a step's proof. This pass makes each
occurrence a theorem of its own and merges those as sibling theorems:

  1. the occurrence is extended to the end of its tactic block (the run, with what follows it in
     the same block, proves the goal before the run); occurrences whose block goes on for more
     than TAIL characters past the run are left out;
  2. `paclib runs` states the goal before the run's first tactic on its own: the hypotheses that
     the goal or its proof mentions become premises (Paclib/Tactic/AU/Runs.lean);
  3. each statement becomes a scratch theorem proved by `intro …` and the block, placed before
     the theorem it came from (with that theorem's `set_option … in`); those that compile stay;
  4. the antiunifier runs on the scratch theorems, each group's occurrences paired as a family,
     and route (c) replays the first one's proof on the general statement;
  5. the file is restored, and each lemma found is inserted before its first instance, which are
     rewritten to `exact L …`. The lemma is kept if it compiles and two or more instances use it.

usage: runs.py MODULE   (on the working copy; normally called by lemmas.py under PACLIB_A2=1)
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, os.path.join(HERE, "..", "e1"))
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402

ROOT = hoist.ROOT
TAIL = 200
MAX_BACK = 4  # tactics a run is extended backwards by, at most
DECL = re.compile(rb"^(?:private |protected |noncomputable )*(?:theorem|lemma) ")


def line_start(src, i):
    return src.rfind(b"\n", 0, i) + 1


def col(src, i):
    return len(src[line_start(src, i):i].decode("utf-8", "replace"))


def block_end(src, start):
    """The end of the tactic block the tactic at `start` is in: the last following line indented at
    least as far as `start`'s column (blank lines inside are kept)."""
    c = col(src, start)
    end = src.find(b"\n", start)
    end = len(src) if end < 0 else end
    pos = end + 1
    while pos < len(src):
        nl = src.find(b"\n", pos)
        nl = len(src) if nl < 0 else nl
        line = src[pos:nl]
        if line.strip():
            if len(line) - len(line.lstrip(b" ")) < c:
                break
            end = nl
        pos = nl + 1
    return end


def decl_prefix(src, name):
    """Where the declaration `name` starts, including its doc comment, attributes and
    `set_option … in` lines, and those `set_option` lines."""
    short = name.split(".")[-1].encode()
    m = None
    for mm in re.finditer(rb"^(?:private |protected |noncomputable )*(?:theorem|lemma) " + re.escape(short) + rb"(?![\w'.])",
                          src, re.M):
        m = mm
        break
    if not m:
        return None, []
    at = m.start()
    opts = []
    while at > 0:
        prev = line_start(src, at - 1)
        line = src[prev:at - 1].strip()
        if line.startswith(b"set_option ") and line.endswith(b" in"):
            opts.insert(0, line.decode())
        elif line.startswith(b"@[") or line.endswith(b"-/"):
            if line.endswith(b"-/") and not line.startswith(b"/-"):
                # a doc comment over several lines: back to its start
                k = src.rfind(b"/-", 0, prev)
                prev = line_start(src, k)
        else:
            break
        at = prev
    return at, opts


def reindent(text, c, to=2):
    out = []
    for k, l in enumerate(text.split("\n")):
        if k == 0:
            out.append(" " * to + l)
        else:
            n = len(l) - len(l.lstrip(" "))
            out.append(" " * (n - c + to) + l.lstrip(" ") if l.strip() else "")
    return "\n".join(out)


def split_binders(sig):
    """A signature's top-level binders (`(h : T)`, `{x : α}`, …) and the rest (` : target`)."""
    out, i, n = [], 0, len(sig)
    pairs = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}
    while True:
        while i < n and sig[i] == " ":
            i += 1
        if i >= n or sig[i] not in pairs:
            return out, sig[i:]
        depth, j = 0, i
        while j < n:
            if sig[j] in pairs:
                depth += 1
            elif sig[j] in pairs.values():
                depth -= 1
                if depth == 0:
                    break
            j += 1
        out.append(sig[i:j + 1])
        i = j + 1


def header_binders(src, at):
    """The binders of the declaration starting at `at` (after its doc comment and options)."""
    m = re.compile(rb"(?:theorem|lemma) \S+").search(src, at)
    if not m:
        return []
    e = src.find(b":=", m.end())
    head = " ".join(src[m.end():e].decode("utf-8", "replace").split())
    bs, _ = split_binders(head)
    return bs


def binder_names(b):
    return b[1:].split(" : ", 1)[0].split()


def earlier_step(src, lo, hi, name):
    """The text of the last step `have name : … := …` between `lo` and `hi`, reindented to two
    spaces, or None."""
    m = None
    for mm in re.finditer(rb"^( *)have " + re.escape(name.encode()) + rb" : ", src[lo:hi], re.M):
        m = mm
    if not m:
        return None
    s = lo + m.start() + len(m.group(1))
    c = col(src, s)
    e = src.find(b"\n", s)
    while e >= 0 and e < hi:
        nl = src.find(b"\n", e + 1)
        nl = len(src) if nl < 0 else nl
        line = src[e + 1:nl]
        if line.strip() and len(line) - len(line.lstrip(b" ")) <= c:
            break
        e = nl
    return reindent(src[s:e].decode().rstrip(), c)


def line_at(src, i):
    """The line containing `i`: (start, end, column of its first non-blank, text)."""
    a = line_start(src, i)
    b = src.find(b"\n", a)
    b = len(src) if b < 0 else b
    ln = src[a:b]
    return a, b, len(ln.decode("utf-8", "replace")) - len(ln.decode("utf-8", "replace").lstrip(" ")), ln.decode("utf-8", "replace")


def step_end(src, s):
    """The end of the tactic at `s`: its line and the lines below it indented further."""
    _, b, c, _ = line_at(src, s)
    while b < len(src):
        nb = src.find(b"\n", b + 1)
        nb = len(src) if nb < 0 else nb
        ln = src[b + 1:nb]
        if ln.strip() and len(ln.decode("utf-8", "replace")) - len(ln.decode("utf-8", "replace").lstrip(" ")) <= c:
            break
        b = nb
    return b


def prev_tactic(src, s):
    """The tactic before the one at `s` in the same block, or, when `s` is the first tactic of a
    step's `by` block, that step (`have h : T := by`): its start, or None."""
    a, _, c, _ = line_at(src, s)
    i = a - 1
    while i > 0:
        pa, _, pc, ln = line_at(src, i)
        if ln.strip():
            if pc == c:
                return pa + pc
            if pc < c:
                st = ln.strip()
                if st.startswith(("have ", "obtain ")) and st.endswith("by"):
                    return pa + pc
                return None
        i = pa - 1
    return None


SKEL_HEAD = re.compile(r"[\s(\[@←]+")


def skeleton(src, s):
    """What two tactics must share to be the same step with other arguments: the tactic word and
    the first lemma it names (`exact eq_of_mem_sphere_of_collinear`, `contrapose!`, `intro`); for a
    step `have h : T := by`, `have` and the skeleton of its first tactic."""
    _, b, c, ln = line_at(src, s)
    st = ln.strip()
    if st.startswith(("have ", "obtain ")):
        if ":=" in st:
            rhs = st.split(":=", 1)[1].strip()
            if rhs == "by":
                nb = src.find(b"\n", b + 1)
                nb = len(src) if nb < 0 else nb
                inner = src[b + 1:nb].decode("utf-8", "replace")
                if inner.strip() and len(inner) - len(inner.lstrip(" ")) > c:
                    return ("have-by", skeleton(src, b + 1 + len(inner) - len(inner.lstrip(" "))))
                return None
            toks = [x for x in SKEL_HEAD.split(rhs) if x]
            return ("have:=", toks[0] if toks else "")
        return None
    toks = [x for x in SKEL_HEAD.split(st) if x]
    if not toks:
        return None
    if toks[0] in ("exact", "apply", "refine", "rw", "rwa", "simp", "simp only", "nlinarith", "linarith", "calc"):
        return (toks[0], toks[1] if len(toks) > 1 else "")
    return (toks[0],)


def extend_back(src, starts, ids):
    """Groups (ids, new starts) of two or more occurrences extended backwards together over
    tactics with the same skeleton, at least one tactic further than `starts`."""
    out = []
    def go(ids, ss, moved, depth=0):
        if depth >= MAX_BACK:
            if moved:
                out.append((list(ids), list(ss)))
            return
        prev = [prev_tactic(src, s) for s in ss]
        parts = {}
        for i, s, p in zip(ids, ss, prev):
            k = skeleton(src, p) if p is not None else None
            if k is not None:
                parts.setdefault(k, []).append((i, p))
        done = set()
        for k, xs in parts.items():
            if len(xs) >= 2:
                go([i for i, _ in xs], [p for _, p in xs], True, depth + 1)
                done |= {i for i, _ in xs}
        if moved:
            out.append((list(ids), list(ss)))
    go(ids, starts, False)
    return out


def merge_runs(mod, taken, log=print):
    """Merge the file's repeated runs; returns log entries in lemmas.py's form."""
    rel = work.rel(mod)
    wp = os.path.join(ROOT, rel)
    tmpd = os.path.join(".lake", "a2", "runs", mod)
    os.makedirs(tmpd, exist_ok=True)
    gp = os.path.join(tmpd, "groups.json")
    subprocess.run([sys.executable, os.path.join(HERE, "groups.py"), mod, ROOT, gp], check=True,
                   stdout=subprocess.DEVNULL)
    groups = json.load(open(gp))["groups"]
    src0 = open(wp, "rb").read()
    def after_by(i, stop):
        """The first tactic of the `by` block that ends the header starting at `i` (a step's or a
        theorem's `:= by` at the end of a line, before any line as far left as `i`)."""
        j = src0.find(b":= by\n", i, stop)
        if j < 0:
            return None
        c = col(src0, i)
        for ln in src0[i:j].split(b"\n")[1:]:
            if ln.strip() and len(ln) - len(ln.lstrip(b" ")) <= c:
                return None
        k = j + len(b":= by")
        while k < stop and src0[k:k + 1] in (b" ", b"\n", b"\r"):
            k += 1
        return k if k < stop else None

    occs = []
    for g in groups:
        if g["kind"] == "family":
            # each member's whole proof is a run: its statement with only the binders it needs
            for k, (name, (a, b)) in enumerate(zip(g["members"], g["spans"])):
                # the span is the member's proof (`by …`) or its whole declaration
                if src0[a:a + 3] in (b"by\n", b"by "):
                    s = a + 2
                    while s < b and src0[s:s + 1] in (b" ", b"\n", b"\r"):
                        s += 1
                    s = s if s < b else None
                else:
                    s = after_by(a, b)
                if s is not None:
                    occs.append(dict(id=f"{g['id']}_{k}", group=g["id"], theorem=name, start=s, end=block_end(src0, s)))
            continue
        # the repeat may begin earlier than its first repeated text: lines with the same tactics
        # and other arguments (`have h := eq_of_mem_sphere_of_collinear … h₁ h₂`) are taken in,
        # in groups of occurrences that agree
        for n, (os_, ss) in enumerate(extend_back(src0, [o["start"] for o in g["occurrences"]],
                                                  list(range(len(g["occurrences"]))))):
            for k, s in zip(os_, ss):
                e = block_end(src0, s)
                if e - max(step_end(src0, s), g["occurrences"][k]["stop"]) > TAIL:
                    continue
                occs.append(dict(id=f"{g['id']}x{n}_{k}", group=f"{g['id']}x{n}",
                                 theorem=g["occurrences"][k]["theorem"], start=s, end=e))
        for k, o in enumerate(g["occurrences"]):
            start = o["start"]
            # a whole step (`have h : T := by …`): the run is its proof
            if src0[start:start + 5] == b"have ":
                s = after_by(start, o["stop"])
                if s is not None:
                    start = s
            e = block_end(src0, start)
            if e - o["stop"] > TAIL:
                continue
            occs.append(dict(id=f"{g['id']}_{k}", group=g["id"], theorem=o["theorem"], start=start, end=e))
    by_group = {}
    for o in occs:
        by_group.setdefault(o["group"], []).append(o)
    occs = [o for os_ in by_group.values() if len(os_) >= 2 for o in os_]
    if not occs:
        return []
    reqs = os.path.join(tmpd, "reqs.json")
    json.dump([dict(id=o["id"], start=o["start"]) for o in occs], open(reqs, "w"))
    goals_p = os.path.join(tmpd, "goals.json")
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "runs"] + work.lean_args(mod) + [mod, reqs, goals_p],
                       env=dict(os.environ, PACLIB_SOURCE_ROOT=ROOT), capture_output=True, text=True)
    if r.returncode != 0:
        log(f"runs: paclib runs failed: {r.stderr[-500:]}")
        return []
    goals = {x["id"]: x for x in json.load(open(goals_p))}
    # 3. scratch theorems
    edits = []
    for o in occs:
        gl = goals.get(o["id"])
        if not gl or not gl["ok"]:
            continue
        at, opts = decl_prefix(src0, o["theorem"])
        if at is None:
            continue
        o["name"] = f"a2_run_{o['id']}"
        o["opts"] = opts + (["open Classical in"] if gl.get("classical") else [])
        body = reindent(src0[o["start"]:o["end"]].decode(), col(src0, o["start"]))
        # binders before the colon, as sibling theorems have them; failing that, the statement
        # with its binders after the colon (and its local definitions as `let`)
        intro = f"  intro {' '.join(gl['names'])}\n" if gl["names"] else ""
        heads = ([(o["id"] + "_m", f"theorem {o['name']}_m {gl['signatureMin']} := by\n")] if gl.get("signatureMin") else []) + \
            ([(o["id"] + "_s", f"theorem {o['name']}_s {gl['signature']} := by\n")] if gl.get("signature") else []) + \
            [(o["id"] + "_v", f"theorem {o['name']}_v : {gl['statement']} := by\n{intro}")]
        for key, head in heads:
            text = "".join(x + "\n" for x in o["opts"]) + f"{head}{body}\n\n"
            edits.append(dict(start=at, end=at, text=text.encode(), key=key))
    kept = batch.apply_batch(mod, wp, edits) if edits else []
    ok = {e["key"] for e in kept}
    json.dump([dict(key=e["key"], ok=e["key"] in ok, text=e["text"].decode()) for e in edits],
              open(os.path.join(tmpd, "scratch.json"), "w"), ensure_ascii=False, indent=0)
    # the variant with the fewest binders that compiles
    for o in occs:
        for v in ("_m", "_s", "_v"):
            if o["id"] + v in ok:
                o["name"] += v
                o["variant"] = v
                ok.add(o["id"])
                break
    scratch = [o for o in occs if o["id"] in ok]
    fams = {}
    for o in scratch:
        fams.setdefault(o["group"], []).append(o)
    fams = {k: v for k, v in fams.items() if len(v) >= 2}
    log(f"runs: {len(occs)} occurrences, {len(goals)} goals ({sum(1 for x in goals.values() if x['ok'])} stated), "
        f"{len(scratch)} scratch theorems compile, {len(fams)} groups")
    # occurrences whose goals are the same statement need no antiunifier: the lemma is that
    # statement, proved by the first one's block (merges with no differing values)
    def norm(o):
        gl = goals[o["id"]]
        if o["variant"] == "_v":
            return gl["statement"]
        s, ns = (gl["signatureMin"], gl["signatureMinNames"]) if o["variant"] == "_m" else (gl["signature"], gl["signatureNames"])
        for i, n in enumerate(ns):
            s = re.sub(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", f"x{i}", s)
        return "sig:" + s
    same = {}
    for k, v in fams.items():
        by_stmt = {}
        for o in v:
            by_stmt.setdefault(norm(o), []).append(o)
        for st, os_ in by_stmt.items():
            if len(os_) >= 2:
                same[(k, st)] = os_
    if not fams:
        open(wp, "wb").write(src0)
        return []
    # 4. the antiunifier on the scratch theorems
    gp2 = os.path.join(tmpd, "families.json")
    json.dump({"groups": [{"kind": "family", "members": [o["name"] for o in v], "id": k} for k, v in fams.items()]},
              open(gp2, "w"))
    rep_p = os.path.join(tmpd, "au.json")
    names = [o["name"] for v in fams.values() for o in v]
    r = subprocess.run(["lake", "env", ".lake/build/bin/paclib", "au", "--max", "30000", "--pairs", "1000",
                        "--seconds", os.environ.get("PACLIB_AU_SECONDS", "600"), "--out", rep_p]
                       + work.lean_args(mod) + [mod] + names,
                       env=dict(os.environ, PACLIB_SOURCE_ROOT=ROOT, PACLIB_AU_GROUPS=gp2,
                                PACLIB_AU_COPY_MAX=os.environ.get("PACLIB_AU_COPY_MAX", "300000")),
                       capture_output=True, text=True)
    open(wp, "wb").write(src0)
    open(os.path.join(tmpd, "au.trace"), "w").write(r.stdout + r.stderr)
    if r.returncode != 0:
        log(f"runs: au failed: {r.stderr[-500:]}")
        return []
    rep = json.load(open(rep_p))
    by_name = {o["name"]: o for o in scratch}
    # identical statements pass the same filters as the antiunifier's candidates: a proof of two
    # or more tactic calls, and not proved by one `grind` or `simp`
    def calls(o):
        c = col(src0, o["start"])
        ls = src0[o["start"]:o["end"]].decode().split("\n")
        # a `calc` counts one call per step
        return 1 + sum(1 for l in ls[1:] if l.strip() and (len(l) - len(l.lstrip(" ")) == c
                                                         or l.lstrip().startswith("_ ")))
    same = {k: v for k, v in same.items() if calls(v[0]) >= 2}
    tests = []
    for i, ((k, st), os_) in enumerate(same.items()):
        gl = goals[os_[0]["id"]]
        head = (f"{gl['signatureMin'] if os_[0]['variant'] == '_m' else gl['signature']}" if st.startswith("sig:")
                else f": {gl['statement']}")
        at, _ = decl_prefix(src0, os_[0]["theorem"])
        for tac in ("grind", "simp"):
            tests.append(dict(start=at, end=at, key=(k, st),
                              text="".join(x + "\n" for x in os_[0]["opts"]).encode() +
                              f"theorem a2_shallow_{i}_{tac} {head} := by\n  intros\n  {tac}\n\n".encode()))
    if tests:
        shallow = {e["key"] for e in batch.apply_batch(mod, wp, tests)}
        open(wp, "wb").write(src0)
        same = {k: v for k, v in same.items() if k not in shallow}
    built, intro_first = {}, set()
    for (k, st), os_ in same.items():
        o0 = os_[0]
        gl = goals[o0["id"]]
        body = reindent(src0[o0["start"]:o0["end"]].decode(), col(src0, o0["start"]))
        if st.startswith("sig:"):
            sig, pre = (gl["signatureMin"] if o0["variant"] == "_m" else gl["signature"]), ""
        else:
            sig = ": " + gl["statement"]
            pre = f"\n  intro {' '.join(gl['names'])}" if gl["names"] else ""
        built[(k, st)] = (sig, pre, body)
    # a premise that the first instance proved in an earlier step of its theorem (`h1 : ∑' n,
    # (1/3)^n = (1 - 1/3)⁻¹`) is proved inside the lemma by that step's text, when that compiles
    tests = []
    for i, ((k, st), os_) in enumerate(same.items()):
        sig, pre, body = built[(k, st)]
        if not st.startswith("sig:"):
            continue
        o0 = os_[0]
        at, _ = decl_prefix(src0, o0["theorem"])
        bs, rest = split_binders(sig)
        keep, steps = [], []
        for b in bs:
            m = re.match(r"\((\S+) : ", b)
            step = m and earlier_step(src0, at, o0["start"], m.group(1))
            if step:
                steps.append(step)
            else:
                keep.append(b)
        if not steps:
            continue
        step_types = []
        for s_ in steps:
            m_ = re.match(r"\s*have (\S+) : (.*) := by$", s_.split("\n")[0])
            if m_:
                step_types.append((m_.group(1), m_.group(2)))
        body2 = "\n".join(steps) + "\n" + body
        # the steps may use the theorem's own hypotheses (`Nat.floor_le hz`): those become
        # premises in their place (`(hz : 0 ≤ z)` for `(hfloor_1 : ↑⌊z⌋₊ ≤ z)`)
        extra = [b for b in header_binders(src0, at)
                 if b not in keep and any(re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", "\n".join(steps))
                                          for n in binder_names(b))]
        for v, bs2 in ((0, keep), (1, keep + extra)):
            if v == 1 and not extra:
                continue
            sig2 = " ".join(bs2 + [rest])
            tests.append(dict(start=at, end=at, key=(k, st, v), group=(k, st), sig=sig2, body=body2,
                              pre=pre, run=body, steps=step_types,
                              text="".join(x + "\n" for x in o0["opts"]).encode() +
                              f"theorem a2_inline_{i}_{v} {sig2} := by{pre}\n{body2}\n\n".encode()))
    if tests:
        # the variants of one lemma are tried in separate batches: edits at one place fail together
        ok = {e["key"] for e in batch.apply_batch(mod, wp, [e for e in tests if e["key"][2] == 0])}
        open(wp, "wb").write(src0)
        second = [e for e in tests if e["key"][2] == 1 and (e["group"] + (0,)) not in ok]
        if second:
            ok |= {e["key"] for e in batch.apply_batch(mod, wp, second)}
            open(wp, "wb").write(src0)
        # a target `P → Q` whose `P` one of the inlined steps proves (`↑⌊z⌋₊ ≤ z → …` after
        # `have hfloor_1 : ↑⌊z⌋₊ ≤ z`) states `Q`: the step is reverted before the run's `intro`
        third = []
        for e in tests:
            if e["key"] not in ok or any(x["group"] == e["group"] for x in third):
                continue
            bs3, rest3 = split_binders(e["sig"])
            for sname, sty in e["steps"]:
                if rest3.startswith(": " + sty + " → "):
                    sig3 = " ".join(bs3 + [": " + rest3[len(": " + sty + " → "):]])
                    i0 = e["body"].index("\n" + e["run"]) if ("\n" + e["run"]) in e["body"] else None
                    if i0 is None:
                        break
                    body3 = e["body"][:i0] + f"\n  revert {sname}" + e["body"][i0:]
                    third.append(dict(e, key=e["group"] + (2,), sig=sig3, body=body3, intro=True,
                                      text=e["text"].decode().split("theorem ", 1)[0].encode() +
                                      f"theorem a2_inline_d{len(third)} {sig3} := by{e['pre']}\n{body3}\n\n".encode()))
                    break
        if third:
            ok |= {e["key"] for e in batch.apply_batch(mod, wp, third)}
            open(wp, "wb").write(src0)
        tests = third + tests
        json.dump([dict(key=str(e["key"]), ok=e["key"] in ok, text=e["text"].decode()) for e in tests],
                  open(os.path.join(tmpd, "inline.json"), "w"), ensure_ascii=False, indent=0)
        inlined = set()
        for e in tests:
            if e["key"] in ok and e["group"] not in inlined:
                inlined.add(e["group"])
                built[e["group"]] = (e["sig"], built[e["group"]][1], e["body"])
                if e.get("intro"):
                    intro_first.add(e["group"])
    for (k, st), os_ in same.items():
        o0 = os_[0]
        gl = goals[o0["id"]]
        sig, pre, body = built[(k, st)]
        rep["candidates"].append(dict(
            u1=dict(decl=os_[0]["name"], kind="theorem"), u2=dict(decl=os_[1]["name"], kind="theorem"),
            route="copy", proof="(copy)", source=st, signature=sig, shallow=False, nontrivial=True, premises=0,
            name=gl.get("name") or f"run_{o0['theorem'].split('.')[-1]}", options=o0["opts"], body=f"{pre}\n{body}",
            apps=[None, None], same=[o["name"] for o in os_], intro=(k, st) in intro_first))
    # candidates between scratch theorems that are proved, print back, are not shallow
    lemmas = {}
    for c in rep["candidates"]:
        if not (c.get("proof") and c.get("source") and not c["shallow"] and c["nontrivial"]):
            continue
        if c["u1"]["kind"] != "theorem" or c["u2"]["kind"] != "theorem":
            continue
        # one lemma per statement and group: the same statement from runs of different lengths
        # (a run and its extensions) must not add up their instances
        grp = by_name[c["u1"]["decl"].split(".")[-1]]["group"] if c["u1"]["decl"].split(".")[-1] in by_name else None
        L = lemmas.setdefault((c["source"], grp), dict(c=c, insts={}))
        if c.get("same"):
            for n in c["same"]:
                L["insts"].setdefault(n, None)
            continue
        for u, app in zip((c["u1"], c["u2"]), c["apps"]):
            n = u["decl"].split(".")[-1]
            if n in by_name:
                L["insts"].setdefault(n, app)
    # 5. the lemmas, best first, each with the instances no better lemma took; all edits are made
    # on the restored file at once, and a lemma left with fewer than two instances is taken out
    plans, used, planned = [], [], set()
    # order: more instances first, then more of the proofs replaced (a sibling theorem's whole proof
    # before a run in its tail), then fewer premises
    def covered(L):
        return sum(by_name[n]["end"] - by_name[n]["start"] for n in L["insts"])
    for source, L in sorted(lemmas.items(), key=lambda kv: (-len(kv[1]["insts"]), -covered(kv[1]),
                                                            kv[1]["c"]["premises"])):
        c = L["c"]
        insts = [(by_name[n], app) for n, app in L["insts"].items()
                 if all(by_name[n]["end"] <= a or by_name[n]["start"] >= b for a, b in used)]
        if len(insts) < 2 or c["source"] in planned:
            continue
        planned.add(c["source"])
        used += [(o["start"], o["end"]) for o, _ in insts]
        base = c["name"]
        # a name that says nothing (`false`, `au_lemma`) is taken from the first instance instead
        if base in ("false", "true", "au_lemma", "eq", "and", "or", "not") or len(base) < 4:
            base = min(insts, key=lambda x: x[0]["start"])[0]["theorem"].split(".")[-1] + "_aux"
        name, k = base, 2
        while name in taken or re.search(rb"(?<![\w.'])" + re.escape(name.encode()) + rb"(?![\w'])", src0):
            name, k = f"{base}_{k}", k + 1
        taken.add(name)
        first = min(insts, key=lambda x: x[0]["start"])[0]
        at, _ = decl_prefix(src0, first["theorem"])
        doc = "".join(x + "\n" for x in c.get("options", [])) + \
            f"/-- Found by the antiunifier (A2, repeated runs): used by {', '.join(sorted({o['theorem'].split('.')[-1] for o, _ in insts}))}. -/\n"
        if c.get("signature"):
            text = f"{doc}theorem {name} {c['signature']} := by{c['body'].rstrip()}\n\n"
        elif c.get("body"):
            text = f"{doc}theorem {name} : {c['source']} := by{c['body'].rstrip()}\n\n"
        else:
            call = c["proof"].split("; ", 1)[1] if c["proof"].startswith("intros; ") else c["proof"]
            text = f"{doc}theorem {name} : {c['source']} := by\n  intros\n  {call}\n\n"
        es = [dict(start=at, end=at, text=text.encode(), key=(name, "lemma"))]
        for o, app in insts:
            if app is None:
                call = (f"exact fun _ => by apply {name} <;> assumption" if c.get("intro")
                        else f"apply {name} <;> assumption")
            else:
                call = "exact " + name + app[len(app.split(" ", 1)[0]):]
            es.append(dict(start=o["start"], end=o["end"], text=call.encode(), key=(name, o["id"])))
        plans.append(dict(name=name, c=c, insts=insts, edits=es))
    if not plans:
        return []
    keys = {e["key"] for e in batch.apply_batch(mod, wp, [e for p in plans for e in p["edits"]])}
    good = [p for p in plans if (p["name"], "lemma") in keys and sum(1 for o, _ in p["insts"] if (p["name"], o["id"]) in keys) >= 2]
    if len(good) < len(plans):
        open(wp, "wb").write(src0)
        keys = {e["key"] for e in batch.apply_batch(mod, wp, [e for p in good for e in p["edits"]])} if good else set()
    out = []
    for p in plans:
        c = p["c"]
        n = sum(1 for o, _ in p["insts"] if (p["name"], o["id"]) in keys)
        if p in good and (p["name"], "lemma") in keys and n >= 2:
            res = f"kept, used {n} times"
        else:
            taken.discard(p["name"])
            res = "skipped: fewer than two instances can be rewritten"
        out.append(dict(round=0, lemma=p["name"], statement=c.get("signature") or c["source"], proof=c["proof"], route="run",
                        premises=c["premises"], instances=len(p["insts"]), result=res,
                        uses=[(o["theorem"].split(".")[-1], "run", "") for o, _ in p["insts"] if (p["name"], o["id"]) in keys],
                        forms=[], notes=[dict(decl=o["theorem"], kind="run", step="", app=app, why=None, errors=None)
                                         for o, app in p["insts"]]))
        log(f"runs: {p['name']}: {res}  [{c['source'][:100]}]")
    return out


if __name__ == "__main__":
    for x in merge_runs(sys.argv[1], set()):
        print(json.dumps(x, ensure_ascii=False)[:400])
