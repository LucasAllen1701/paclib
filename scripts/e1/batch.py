"""E1 Stage B: apply many text edits with few compiles (piece 4, the full run).

`apply_batch` applies a set of non-overlapping edits, compiles once, and when there are errors
drops the edits they point to (the edit whose new text contains the error, else the nearest edit
before it in the same declaration) and compiles again, until the file is clean. The candidate is
compiled as a scratch copy next to the working copy, which is only replaced once a candidate
compiles, so an interrupted run always leaves a compiling working copy.
"""
import os, re, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
import work  # noqa: E402

DECL = re.compile(rb"\n(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|example|instance|abbrev) ")


def compile_errors(mod, path):
    """Line numbers (1-based) of the errors in the file at path, or None if lean itself failed."""
    r = subprocess.run(["lake", "env", "lean"] + work.lean_args(mod) + [path],
                       capture_output=True, text=True)
    out = r.stdout + r.stderr
    lines = []
    for l in out.splitlines():
        m = re.match(r".*?:(\d+):\d+: error", l)
        if m:
            lines.append(int(m.group(1)))
    if r.returncode != 0 and not lines:
        return None, out[-500:]
    return lines, out


def error_messages(log):
    """line -> the first lines of the error reported there."""
    out, cur = {}, None
    for l in log.splitlines():
        m = re.match(r".*?:(\d+):\d+: error:?\s*(.*)", l)
        if m:
            cur = int(m.group(1))
            out.setdefault(cur, m.group(2).strip())
        elif re.match(r".*?:\d+:\d+: (warning|info)", l):
            cur = None
        elif cur is not None and len(out[cur]) < 400 and l.strip():
            out[cur] += " | " + l.strip()
    return out


def note_error(e, msg):
    """Record why an edit was dropped (the owner's rule of 2026-12-18), on its log record too."""
    if not msg or e.get("error"):
        return
    e["error"] = msg[:400]
    if isinstance(e.get("rec"), dict):
        e["rec"]["error"] = msg[:400]


def decl_spans(src):
    starts = [0] + [m.start() + 1 for m in DECL.finditer(src)] + [len(src)]
    return list(zip(starts[:-1], starts[1:]))


def apply_batch(mod, wp, edits, max_rounds=8, compile=None):
    """edits: dicts with start, end (byte offsets into the current file) and text (bytes).
    Returns the edits kept (all others dropped). The working copy is updated in place. `compile` stands in for
    `compile_errors`."""
    src = open(wp, "rb").read()
    edits = sorted(edits, key=lambda e: e["start"])
    # drop overlaps (keep the first)
    clean, last = [], -1
    for e in edits:
        if e["start"] >= last:
            clean.append(e)
            last = e["end"]
    live = clean
    tmp = wp[:-5] + ".e1tmp.lean"
    for _ in range(max_rounds):
        if not live:
            break
        out, regions, pos = [], [], 0
        for e in live:
            out.append(src[pos:e["start"]])
            a = sum(len(x) for x in out)
            out.append(e["text"])
            regions.append((a, a + len(e["text"])))
            pos = e["end"]
        out.append(src[pos:])
        new = b"".join(out)
        open(tmp, "wb").write(new)
        errs, log = (compile or compile_errors)(mod, tmp)
        if errs is None:
            os.remove(tmp)
            return []
        if not errs:
            os.replace(tmp, wp)
            return live
        # line -> byte offset
        line_off = [0]
        for i, ch in enumerate(new):
            if ch == 10:
                line_off.append(i + 1)
        spans = decl_spans(new)
        bad = set()
        msgs = error_messages(log)
        for ln in errs:
            off = line_off[min(ln - 1, len(line_off) - 1)]
            eol = line_off[ln] if ln < len(line_off) else len(new)
            # an edit can begin in the middle of the line, as the proof of `have h : T := …` does
            hit = [i for i, (a, b) in enumerate(regions) if a < eol and off < b]
            if not hit:
                d = next(((a, b) for a, b in spans if a <= off < b), None)
                before = [i for i, (a, b) in enumerate(regions) if b <= off and d and a >= d[0]]
                if before:
                    hit = [before[-1]]
                else:
                    # an error with no edit before it in its declaration: drop every edit there
                    hit = [i for i, (a, b) in enumerate(regions) if d and d[0] <= a < d[1]]
            bad.update(hit)
            for i in hit:
                note_error(live[i], msgs.get(ln, ""))
        if not bad:
            os.remove(tmp)
            return []
        # edits that only make sense together (a lemma and its uses) are dropped together
        groups = {live[i].get("group") for i in bad} - {None}
        bad |= {i for i, e in enumerate(live) if e.get("group") in groups}
        live = [e for i, e in enumerate(live) if i not in bad]
    if os.path.exists(tmp):
        os.remove(tmp)
    return []
