# paclib
paclib: Patterns, Abstractions, Constructions. A Lean 4 library of shared structure mined from existing Lean code, found with DreamCoder-style library learning.

## Design

The full design, including the DreamCoder mapping, the IR, and the milestones, is in [SPEC.md](SPEC.md).

## Status

Milestone M0 (infrastructure) is done: proof terms are extracted from Lean files into the paclib IR
and round-trip back through Lean and the kernel for 100% of the toy corpus and 99.7% of the
Mathlib slice. See [docs/M0.md](docs/M0.md). The package is pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

Milestone M1a (the `have`/`show` normal form, printed as ordinary Lean with notation and `rw`
steps restored) is done: normal forms round-trip for 100% of the toy corpus and 99.7% of the
Mathlib slice. See [docs/M1a.md](docs/M1a.md).

Milestone M1b (library learning with Stitch over the normal forms; `simp` calls that leave a goal
are kept as tactic steps) is done: every learned lemma and every rewritten proof is kernel-checked;
the slice shrinks by 0.77% with 7 learned lemmas (`Paclib/Learned/Slice.lean`), all of them `simp`
boilerplate rather than mathematics. See [docs/M1b.md](docs/M1b.md).

Milestone M1c (compression of tactic scripts over 3,832 written theorems from 123 Mathlib order and
ordered-algebra files) is done: 4 learned tactic macros (`Paclib/Learned/Tactics.lean`), −0.41%,
every rewritten proof compiles; the recurring structure is within-file copy-paste between sibling
lemmas, plus boilerplate. The recommendation is **no-go for M2 as specified**. See
[docs/M1c.md](docs/M1c.md).

Milestone M4a (statement-level generalization: anti-unify the statements of sibling theorems into
general theorems, rewrite the members as one-line uses) is done, with a **FAIL** against the bar
fixed in SPEC §8 before the run. Statement families are common (865 families, 62.6% of the written
theorems), but only 30 general theorems can be proved and none saves more than its declaration
costs: 0 kept, 0.00% saved. The proved ones compile in place and are listed in
`Paclib/Learned/Statements.lean`. See [docs/M4a.md](docs/M4a.md).

Case study: [Euclid–Euler](docs/case-studies/euclid-euler/README.md) runs the pipeline on a
hand-written proof and on Mathlib's Archive proof. M1c finds the block the hand-written proof
repeats, but as a macro; stating it as a lemma by hand shortens the proof by 42% and makes it
readable.

```sh
lake build
lake exe paclib extract ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
# normal forms for review: data/ToyCorpus.*.nf.lean; --flatten full for the G1 shape
scripts/stitch.sh   # builds Stitch (needs cargo)
lake exe paclib compress --data data --learned /tmp/Learned.lean ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
```
Notes on the hardware this runs on, including GPU support, are in [docs/compute.md](docs/compute.md).
