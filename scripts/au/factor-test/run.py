#!/usr/bin/env python3
"""Run `factor.py --write` on the two example files of this folder, in a small project of their own, and check what it makes of them.

Needs `lake build paclib` and Mathlib. It takes about half a minute.
"""
import json, os, pathlib, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[2]
FILES = ["FactorTest", "FactorTest2"]

# (way, lemma or theorem): the places that call it
WANT = {
    ("same", "FactorTest.two_mul_mul_le_sq_add_sq"):
        ["FactorTest2: FactorTest.two_mul_le_of_sq_add_sq_le / h0", "FactorTest: FactorTest.sum_sq_pos / h", "FactorTest: FactorTest.two_mul_le / key"],
    # a theorem that is there already
    ("same", "FactorTest.sq_le_sq_add"): ["FactorTest2: FactorTest.sq_le_of_sq_add_lt / h1", "FactorTest: FactorTest.sq_le_of_sq_add_le / h1"],
    ("near", "FactorTest.Nat.Prime.dvd_mul_of_dvd_sq"): ["FactorTest: FactorTest.dvd_mul_self_three", "FactorTest: FactorTest.dvd_mul_self_two"],
    # the second general lemma, which has no calls
    ("near", "FactorTest.Nat.Prime.dvd_mul_of_dvd_pow"): [],
    ("inside", "FactorTest.mul_one_le"): ["FactorTest: FactorTest.abs_bounds / h1", "FactorTest: FactorTest.abs_bounds / h2"],
}


def sh(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{' '.join(map(str, cmd))} fails:\n{(r.stdout + r.stderr)[-3000:]}")
    return r.stdout


def main():
    bad = []
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        p, out = d / "project", d / "out"
        (p / ".lake").mkdir(parents=True)
        # the same Mathlib as paclib's, which is there already
        (p / ".lake/packages").symlink_to((REPO / ".lake/packages").resolve())
        shutil.copy(REPO / "lean-toolchain", p)
        manifest = json.loads((REPO / "lake-manifest.json").read_text())
        (p / "lake-manifest.json").write_text(json.dumps(dict(manifest, name="factorTest")))
        mathlib = (REPO / "lakefile.toml").read_text().split("[[require]]")[1].split("[[")[0]
        (p / "lakefile.toml").write_text('name = "factorTest"\n\n[[require]]' + mathlib + '[[lean_lib]]\nname = "FactorTest"\n\n[[lean_lib]]\nname = "FactorTest2"\n')
        for f in FILES:
            shutil.copy(HERE / f"{f}.lean", p)
        sh(["lake", "build"] + FILES, p)
        print(sh([sys.executable, REPO / "scripts/au/factor.py", "--project", p, "--out", out, "--write"] + FILES, d).strip())
        report = json.loads((out / "report.json").read_text())
        got = {(r["way"], r["name"]): sorted(c["place"] for c in r["calls"]) for r in report["repeats"] if r.get("name")}
        for k in sorted(WANT.keys() | got.keys()):
            if WANT.get(k) != got.get(k):
                bad.append(f"{k[0]} {k[1]}: expected calls in {WANT.get(k)}, got {got.get(k)}")
        # what was written is what the patch says, and the project still builds
        sh(["lake", "build"] + FILES, p)
        for f in FILES:
            new = (p / f"{f}.lean").read_text()
            shutil.copy(HERE / f"{f}.lean", p)
            sh(["patch", "-p1", "-i", out / f"{f}.patch"], p)
            if (p / f"{f}.lean").read_text() != new:
                bad.append(f"{f}.patch is not the change that was written")
        if bad:
            print((out / "report.md").read_text())
    print("\n".join(bad) or "All as expected.")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
