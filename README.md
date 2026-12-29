# paclib
paclib: Patterns, Abstractions, Constructions. A Lean 4 library of shared structure mined from existing Lean code, found with DreamCoder-style library learning.

## Design

The philosophy, the goals, the tools and the milestones are in [SPEC.md](SPEC.md). The original design,
including the DreamCoder mapping and the IR, is in [docs/SPEC-v0.7.md](docs/SPEC-v0.7.md); section numbers
in the code and in older write-ups refer to it.

## Status

Milestone M0 (infrastructure) is done: proof terms are extracted from Lean files into the paclib IR
and round-trip back through Lean and the kernel for 100% of the toy corpus and 99.7% of the
Mathlib slice. See [docs/M0.md](docs/M0.md). The package is pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

Milestone M1a (the `have`/`show` normal form, printed as ordinary Lean with notation and `rw`
steps restored) is done: normal forms round-trip for 100% of the toy corpus and 99.7% of the
Mathlib slice. See [docs/M1a.md](docs/M1a.md).

Milestone M1b (library learning with Stitch over the normal forms; `simp` calls that leave a goal
are kept as tactic steps) is done: every learned lemma and every rewritten proof is kernel-checked;
the slice shrinks by 0.77% with 7 learned lemmas (`deprecated/Learned/Slice.lean`), all of them `simp`
boilerplate rather than mathematics. See [docs/M1b.md](docs/M1b.md).

Milestone M1c (compression of tactic scripts over 3,832 written theorems from 123 Mathlib order and
ordered-algebra files) is done: 4 learned tactic macros (`deprecated/Learned/Tactics.lean`), −0.41%,
every rewritten proof compiles; the recurring structure is within-file copy-paste between sibling
lemmas, plus boilerplate. The recommendation is **no-go for M2 as specified**. See
[docs/M1c.md](docs/M1c.md).

Milestone M4a (statement-level generalization: anti-unify the statements of sibling theorems into
general theorems, rewrite the members as one-line uses) is done, with a **FAIL** against the bar
fixed in SPEC §8 before the run. Statement families are common (865 families, 62.6% of the written
theorems), but only 30 general theorems can be proved and none saves more than its declaration
costs: 0 kept, 0.00% saved. The proved ones compile in place and are listed in
`deprecated/Learned/Statements.lean`. See [docs/M4a.md](docs/M4a.md).

Case study: [Euclid–Euler](docs/case-studies/euclid-euler/README.md) runs the pipeline on a
hand-written proof and on Mathlib's Archive proof. M1c finds the block the hand-written proof
repeats, but as a macro; stating it as a lemma by hand shortens the proof by 42% and makes it
readable.

Milestone M1d (the M1c pipeline and the M4a census rerun on less curated corpora: Tao's *Analysis
I* companion, Mathlib's Archive and Counterexamples, and compfiles) is done, **INCONCLUSIVE** by
its bar and in practice "the method is the limit": the best net saving is −1.42%, and what recurs
across files is plumbing. See [docs/M1d.md](docs/M1d.md).

**M1 is closed and M2 (and M3) dropped**: learned abstractions as a compression objective save at
most 1.5% net on about 13,000 theorems in five corpora. See
[docs/M1-summary.md](docs/M1-summary.md), which also covers C1.

Milestone C1 (can the Euclid–Euler move, stating a repeated fact as a lemma, be done
systematically by flagging repeated structure and suggesting one lemma per group?) is done, with
a **FAIL** against its bar: 21% of 372 flagged groups got a compiling lemma, and 4 of 24 files
shrank by 10% or more; 57% of the kept lemmas are real mathematics or a proof technique. The
lemma-suggester tool is not built, and C1 closes that line only. paclib continues with a new
direction, automating the `have`/`show` factoring style of the Euclid–Euler clean-up. See
[docs/C1.md](docs/C1.md).

The naming tool, `#suggest_name`, takes a statement and suggests Mathlib-style names for it. On
Mathlib files kept aside, Mathlib's own name is the first suggestion for 33% of theorems and among the
first five for 47%. See [docs/naming.md](docs/naming.md).

Milestone A4 (the antiunifier names its lemmas with the naming tool, matches statements across
files, and places each lemma by the rule of SPEC §9.1) is done: on 13 files of Tao's measure theory
companion, 228 of 268 groups of the same statement are factored out, 18 of the 22 that span files,
and every file passes the gate. See [docs/A4.md](docs/A4.md). Of the 53 lemmas that mention only
Mathlib, 27 are not proved by `exact?` from Mathlib. After a second pass 13 of them are in `Paclib/` (the `Lemmas`
library), in general form, and 14 are out as cases of one Mathlib theorem. A lemma that `exact?` proves stays out of paclib and is recorded with its Mathlib proof
(SPEC §9.1, [docs/exact-rule.md](docs/exact-rule.md)).

paclib now works through a list of AI-written Lean repositories, definitions and basic lemmas first
([docs/corpora.md](docs/corpora.md)). So far it has lemmas and general definitions from
[formal-math and openai/math](docs/A5-library.md), [crypto-notes](docs/crypto-notes.md),
[CSLib and formal-conjectures](docs/cslib-formal-conjectures.md), [Tau Ceti and abc-lean](docs/tau-ceti-abc-lean.md),
[the Stacks project](docs/stacks.md), [the classification of finite simple groups](docs/cfsg.md), and [gln](docs/gln.md).

`python3 scripts/hform/run.py PATH...` puts the proofs of Lean files or folders into H-form, checks the result, and lists the
proofs it could not finish (SPEC §6.5). Every proof in `Paclib/` is in H-form, and CI checks it.

The generalization tools turn constants into variables. `generalize_decl Preserves := Monotone, StrictMono, Antitone` writes
the definition that covers all three, with a link to each, and `lake exe paclib common` searches a library for such groups.
For a lemma, the properties of the constants that its proof uses become hypotheses. Results that say nothing new are
dropped (SPEC §9.4). On unseen Mathlib files, 23 of 30 general lemmas and 21 of 30 general definitions were worth stating,
which passes the bar, the second one narrowly (**PASS**, after a first version that failed). See
[docs/generalize.md](docs/generalize.md).

`python3 scripts/bundles/run.py` lists the sets of hypotheses that come up most in a library, in its theorems and in the steps of
their proofs. They are candidates for structures. `run.py families` reads those for two, three or four objects as families of any size,
such as three rings with homomorphisms between them, and Lean checks that the original is a case. Theorems about three rings are then stated for a
system of any number of rings, and `generalize_decl NEW := THM over RingSystem` writes them. See [docs/bundles.md](docs/bundles.md).

The antiunifier has read all of paclib and part of Tau Ceti, whose repeated steps gave 24 lemmas. Statements that differ in one constant
are only listed. See [docs/antiunifier-runs.md](docs/antiunifier-runs.md). What all of these tools found when they ran on paclib itself, and what went
into the library because of it, is in [docs/existing-tools.md](docs/existing-tools.md).

`python3 scripts/patterns/run.py` lists the shapes that come up most in proofs in H-form: how a goal is proved from facts, whatever the
facts are. See [docs/patterns.md](docs/patterns.md).

`python3 scripts/graph/run.py --out FILE.html` draws which result of paclib uses which, with the basic definitions and lemmas in the bottom layer. See
[docs/graph.md](docs/graph.md).

`python3 scripts/english/run.py --out FILE.md PATH...` puts statements and proofs in English. It uses a list of phrases and no language model, so the
same Lean always gives the same English. See [docs/english.md](docs/english.md).

`python3 scripts/review/run.py` checks what a branch adds to the library: no new lemma that `exact?` proves from Mathlib or that
paclib already has, no `sorry`, and no extra axioms. It also lists the few things that a person should look at, for the top of the
pull request. CI runs it on every pull request (SPEC §9.6).

Independent reviews of each milestone from M1c on are in [docs/reviews/](docs/reviews/).

```sh
lake build
lake exe paclib extract ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
# normal forms for review: data/ToyCorpus.*.nf.lean; --flatten full for the G1 shape
scripts/stitch.sh   # builds Stitch (needs cargo)
lake exe paclib compress --data data --learned /tmp/Learned.lean ToyCorpus.Logic ToyCorpus.Nat ToyCorpus.List ToyCorpus.Shared
```
Notes on the hardware this runs on, including GPU support, are in [docs/compute.md](docs/compute.md).
