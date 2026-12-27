#!/usr/bin/env python3
"""E1: the H-formalizer metaprogram (Paclib/Tactic/HForm.lean) on one working copy.

Runs `paclib hform` on the theorems listed in data/e1/hform/MODULE.only (default: every theorem),
replaces each checked new proof in the working copy, and keeps the ones with which the file still
compiles (batch.apply_batch). Log: data/e1/hform/MODULE.json.

Usage: python3 scripts/e1/hform.py MODULE [--all]
"""
import argparse, json, os, subprocess, sys

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.join(HERE, "..", "c1"))
sys.path.insert(0, HERE)
import work  # noqa: E402
import hoist  # noqa: E402
import batch  # noqa: E402

ROOT = hoist.ROOT
OUT = "data/e1/hform"


MEM_CAP_KB = int(os.environ.get("PACLIB_HF_MEM_KB", "6000000"))


def tree_rss(root):
    """Resident memory (KB) of `root` and all its descendants."""
    kids, rss = {}, {}
    for d in os.listdir("/proc"):
        if not d.isdigit():
            continue
        try:
            st = open(f"/proc/{d}/status").read()
        except OSError:
            continue
        pp = int(st.split("PPid:")[1].split()[0])
        kids.setdefault(pp, []).append(int(d))
        rss[int(d)] = int(st.split("VmRSS:")[1].split()[0]) if "VmRSS:" in st else 0
    tot, todo = 0, [root]
    while todo:
        p = todo.pop()
        tot += rss.get(p, 0)
        todo += kids.get(p, [])
    return tot


def run_capped(cmd, env, quiet=False):
    """Run `cmd`; kill its process group if it uses more than MEM_CAP_KB. Returns (rc, stderr tail)."""
    import signal, tempfile, time
    with tempfile.TemporaryFile("w+") as ef:
        p = subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=ef, text=True, start_new_session=True)
        killed = False
        while p.poll() is None:
            if tree_rss(p.pid) > MEM_CAP_KB:
                os.killpg(p.pid, signal.SIGKILL)
                killed = True
            time.sleep(1)
        ef.seek(0)
        err = ef.read()
        if not quiet:
            sys.stderr.write(err)
        return (-9 if killed else p.returncode), err


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mod")
    ap.add_argument("--all", action="store_true")
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    out = f"/tmp/e1-hform-{a.mod}.json"
    only = [] if a.all else ["--only", f"{OUT}/{a.mod}.only"]
    env = dict(os.environ, PACLIB_SOURCE_ROOT=ROOT)
    cmd = lambda o, on: (["lake", "env", ".lake/build/bin/paclib", "hform", "--out", o] + on
                         + work.lean_args(a.mod) + [a.mod])
    rc, err = run_capped(cmd(out, only), env)
    if rc == 0:
        j = json.load(open(out))
    elif a.all:
        sys.exit(f"hform failed:\n{err[-3000:]}")
    else:
        # one theorem took all the memory (or crashed): one process per theorem, under a cap
        print(f"hform failed on the whole file ({err[-300:]!r}); one theorem at a time", file=sys.stderr)
        j = {"seconds": 0, "theorems": []}
        for thm in open(f"{OUT}/{a.mod}.only").read().split():
            one = f"/tmp/e1-hform-{a.mod}.one"
            open(one, "w").write(thm + "\n")
            o1 = f"/tmp/e1-hform-{a.mod}.{thm}.json"
            rc, err = run_capped(cmd(o1, ["--only", one]), env)
            if rc == 0:
                j1 = json.load(open(o1))
                j["seconds"] += j1["seconds"]
                j["theorems"] += j1["theorems"]
            else:
                why = "out of memory" if rc == -9 else f"crashed: {err[-200:]}"
                print(f"{thm}: {why}", file=sys.stderr)
                j["theorems"].append({"theorem": thm, "ok": False, "why": why})

    wp = os.path.join(ROOT, work.rel(a.mod))
    edits = []
    for t in j["theorems"]:
        if not t.get("ok"):
            continue
        pad = " " * t["col"]
        text = "by\n" + "\n".join(pad + l for l in t["lines"])
        edits.append({"start": t["start"], "end": t["end"], "text": text.encode(), "theorem": t["theorem"],
                      "rec": {"theorem": t["theorem"]}})
    kept = batch.apply_batch(a.mod, wp, edits)
    keptN = {e["theorem"] for e in kept}
    log = []
    for t in j["theorems"]:
        rec = {k: t.get(k) for k in ("theorem", "ok", "why", "steps", "inline", "merges", "wraps")}
        rec["result"] = "kept" if t["theorem"] in keptN else ("dropped by the file check" if t.get("ok") else "not built")
        e = next((e for e in edits if e["theorem"] == t["theorem"]), None)
        if e and "error" in e:
            rec["error"] = e["error"]
        rec["lines"] = t.get("lines")
        log.append(rec)
    json.dump({"module": a.mod, "seconds": j["seconds"], "theorems": log}, open(f"{OUT}/{a.mod}.json", "w"),
              indent=1, ensure_ascii=False)
    built = sum(1 for t in j["theorems"] if t.get("ok"))
    print(f"{a.mod}: {len(j['theorems'])} theorems, {built} new proofs checked in Lean, {len(kept)} kept")


if __name__ == "__main__":
    main()
