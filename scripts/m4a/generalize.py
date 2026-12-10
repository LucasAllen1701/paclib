#!/usr/bin/env python3
"""M4a Stage B, step 1-2: generalize every Stage A family with `lake exe paclib generalize`.

For each family of data/m4a/census.json (largest expected saving first), writes a job with the
members' proof text, tokens (offsets relative to the proof body), resolved constants, simp/rw
lemmas and scope, groups families by the set of modules they need, runs at most JOBS Lean
processes at once and collects one JSON result per family in OUT/gen/*.jsonl.
"""
import argparse, collections, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "m1c"))
import compress as m1c  # noqa: E402

ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))


def load_records(data, modules):
    recs = {}
    for mod in modules:
        with open(os.path.join(data, f"{mod}.tactics.jsonl")) as fh:
            for line in fh:
                x = json.loads(line)
                recs[(mod, x["start"])] = x
    return recs


def member(t, rec):
    used = [k[4] for k in rec["toks"] if k[4]]
    used += [n.removeprefix("← ") for _, ls in rec["simpUsed"] for n in ls]
    used += [n for _, ls in rec["rwUsed"] for n in ls]
    return {"name": t.name, "module": t.module, "scope": rec["scope"], "proof": t.text,
            "srcSize": t.src_size, "used": list(dict.fromkeys(used)),
            "scopeLocals": rec.get("scopeLocals"),
            "toks": [[k[0] - t.start, k[1] - t.start, k[2], k[4]] for k in t.toks]}


def gen_name(i):
    return f"PacGen.g{i:04d}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default=os.path.join(ROOT, "data", "m4a"))
    ap.add_argument("--corpus", default=os.path.join(ROOT, "scripts", "m1c", "corpus.txt"))
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("M4A_JOBS", "3")))
    ap.add_argument("--heartbeats", type=int, default=400000)
    ap.add_argument("--only", type=int, nargs="*", help="family ids (for testing)")
    args = ap.parse_args()

    mods = open(args.corpus).read().split()
    files, thms = m1c.load(args.data, mods)
    recs = load_records(args.data, mods)
    census = json.load(open(os.path.join(args.data, "census.json")))
    fams = census["families"]
    # largest expected saving first: the members' proof characters
    order = sorted(range(len(fams)), key=lambda i: -fams[i]["proofChars"])
    groups = collections.defaultdict(list)
    for fid in order:
        if args.only and fid not in args.only:
            continue
        f = fams[fid]
        ms = [member(thms[j], recs[(thms[j].module, thms[j].start)]) for j in f["theoremIdx"]]
        key = tuple(sorted(set(f["modules"])))
        groups[key].append({"id": fid, "genName": gen_name(fid), "members": ms})

    gdir = os.path.join(args.data, "gen")
    os.makedirs(gdir, exist_ok=True)
    tasks = []
    for n, (key, fs) in enumerate(sorted(groups.items(), key=lambda kv: -len(kv[1]))):
        job = os.path.join(gdir, f"job{n:03d}.json")
        json.dump({"imports": list(key), "families": fs}, open(job, "w"))
        tasks.append((job, os.path.join(gdir, f"out{n:03d}.jsonl"), len(fs)))

    def run(t):
        job, out, k = t
        if os.path.exists(out):
            want = {f["id"] for f in json.load(open(job))["families"]}
            if {json.loads(l)["id"] for l in open(out)} == want:
                return job, 0, "cached"
        p = subprocess.run(["lake", "env", os.path.join(ROOT, ".lake", "build", "bin", "paclib"), "generalize", "--job", job, "--out", out,
                            "--heartbeats", str(args.heartbeats)], cwd=ROOT,
                           capture_output=True, text=True)
        return job, p.returncode, p.stderr[-500:]

    print(f"{sum(t[2] for t in tasks)} families in {len(tasks)} jobs, {args.jobs} at a time",
          flush=True)
    with ThreadPoolExecutor(args.jobs) as ex:
        for job, rc, err in ex.map(run, tasks):
            print(f"{os.path.basename(job)}: rc={rc} {err.strip()[:300]}", flush=True)


if __name__ == "__main__":
    main()
