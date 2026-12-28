#!/usr/bin/env python3
"""Read the proofs of `Examples.lean`, and compare their shapes and what recurs with what has to come out.

Needs `lake build paclib`. It takes a few seconds and does not need Mathlib.
"""
import pathlib, subprocess, sys, tempfile

import mine, run

HERE = pathlib.Path(__file__).resolve().parent

PAIR = "exact ⟨_, _⟩"
CASES = "; · exact _; · exact _"
SHAPES = {
    "pair_term": [PAIR], "pair_tactic": [PAIR], "pair_refine": [PAIR], "pair_fields": [PAIR], "triple": ["exact ⟨_, _, _⟩"],
    "iff_term": ["exact ⟨fun h ↦ _, _⟩"],
    "fun_tactic": ["exact fun h h ↦ _"], "fun_term": ["exact fun h h ↦ _"],
    "trans_dot": ["exact Eq.trans _ _"], "trans_const": ["exact Eq.trans _ _"], "trans_symm": ["exact Eq.trans _ (Eq.symm _)"],
    "parts": [PAIR], "witness": ["exact ⟨○, Or.inr rfl⟩"], "cases_or": ["cases _" + CASES],
    "steps": ["exact Eq.trans _ (Eq.symm _)", "simp", "rw [_]; exact _"],
    "ind": ["induction | succ => exact _ | zero => exact _"],
    "split_term": ["by_cases" + CASES], "split_tactic": ["by_cases" + CASES],
    "mp_apply": ["exact Iff.mp _ _"], "subst_term": ["exact _ ▸ _"],
    "object": ["exact _ (Nat.lt_of_lt_of_le Nat.succ_pos (by omega))"],
}
# shapes with two moves or more in at least two theorems
RECUR = {"exact Eq.trans _ (Eq.symm _)": {"steps", "trans_symm"}}


def main():
    with tempfile.TemporaryDirectory() as d:
        out = pathlib.Path(d) / "out.jsonl"
        subprocess.run([sys.executable, str(HERE / "run.py"), "read", "--out", str(out), str(HERE / "Examples.lean")], cwd=run.ROOT, check=True)
        rows, _ = mine.load([out])
    got = {}
    for r in rows:
        got.setdefault(r["decl"].split(".")[-1], []).append(mine.text(r["tree"]))
    assert got == SHAPES, "\n".join(f"{n}:\n  got  {got.get(n)}\n  want {SHAPES.get(n)}" for n in {*got, *SHAPES} if got.get(n) != SHAPES.get(n))
    found = {p["text"]: {d.split(".")[-1] for d in p["decls"]} for p in mine.mine(mine.Miner(mine.simplified(rows), 2), 1) if p["size"] > 1}
    assert found == RECUR, f"\ngot  {found}\nwant {RECUR}"
    print("ok")


if __name__ == "__main__":
    main()
