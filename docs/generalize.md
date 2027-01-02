# The generalization tools

## What it should do

Two kinds of generalization, as the project owner described them (2026-12-26):

- **Definitions.** Constants become variables. The old definition is the new one at those constants.
- **Lemmas.** Start from the proof. Constants become variables, and the properties of those constants that
  the proof uses become new hypotheses.

The general form is added next to the original, the original keeps its statement, and a link gives it back. The kernel checks both.

Being correct is not enough. The tools keep a result only if it follows the rules of [SPEC §9.4](../SPEC.md#94-general-forms): a general definition must cover two or more
definitions and have a lemma in common to all of them, and a general lemma must not have a hypothesis that is nearly the
theorem or a step of its proof.

`generalize_decl` refuses a result that breaks a rule and says which one. `(keep)` overrides it, for trying things out. "Nearly the theorem", "a step" and "useful" are judged by the tool with simple
tests, so a person still reads what goes into the library.

This page is about the two main tools. [Weaker classes](weaker-classes.md), [theorems for systems of rings](ring-systems.md), [join](join.md) and [families](families.md) have pages of their own.

## Which command for what

The generalization tools were built one after another, and some are described on other pages. This is all of them. `THM` is a theorem.

| You want to | Use | More |
|---|---|---|
| Turn a constant of a theorem into a variable, such as `ℝ`, `+` or `Set.Icc` | `#generalize THM over CONSTANT` | [below](#using-it) |
| Use weaker classes for a type variable of a theorem, such as a semiring for a ring | `#generalize THM over R` | [weaker-classes.md](weaker-classes.md) |
| State a theorem about two to six rings for a system of any number | `#generalize THM over RingSystem` | [ring-systems.md](ring-systems.md) |
| Write one definition that covers several | `generalize_decl NEW := DEF₁, DEF₂, …` | [below](#using-it) |
| Add the general form to the file, and not only see it | `generalize_decl NEW := THM over …` | [below](#using-it) |
| Try every constant of every theorem in some modules | `lake exe paclib gen`, or `scripts/gen/batch.py` for a random sample | [Running it](#running-it) |
| Find type classes that are too strong, in all of paclib | `python3 scripts/gen/classes.py find OUT` | [weaker-classes.md](weaker-classes.md) |
| Find definitions in a library that are cases of one | `lake exe paclib common` | [Running it](#running-it) |
| Read a set of hypotheses about two or more objects as a family of any size | `#family THM` | [families.md](families.md) |

What to import in a Lean file: `Paclib.Tactic.Gen` for the commands, and also `Paclib.Tactic.Gen.Classes` for type variables, `Paclib.Tactic.Gen.System` with
`Paclib.Algebra.Ring.CompTypeclasses` for systems of rings, and `Paclib.Tactic.Families` for `#family`.
Build them first. `lake build paclib` does not include the second and third: `lake build Paclib.Tactic.Gen.Classes Paclib.Tactic.Gen.System`.

What came of running them on paclib is in [existing-tools.md](existing-tools.md): most lemmas that became more general there did so because of these tools.

**What none of them does:** find what to generalize inside one proof, such as two halves that are the same with two maps swapped ([`#repeats`](repeats.md) looks for those), or change the proof when another
one would need less.

## Using it

```lean
import Paclib.Tactic.Gen

theorem le_of_mem {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Icc a b) : a ≤ b := by
  rw [Set.mem_Icc] at h; exact h.1.trans h.2

#generalize le_of_mem over Set.Icc
-- (icc : α → α → Set α) (h_mem_Icc : ∀ {a b x : α}, x ∈ icc a b ↔ a ≤ x ∧ x ≤ b) … (h : x ∈ icc a b) : a ≤ b
```

For definitions, name the ones to cover:

```lean
generalize_decl Preserves := Monotone, StrictMono, Antitone
-- Preserves α r β s f := ∀ ⦃a b : α⦄, r a b → s (f a) (f b)
-- Preserves.monotone_iff f : Monotone f ↔ Preserves α (· ≤ ·) β (· ≤ ·) f, and two more links

generalize_decl Preserves.comp := Monotone.comp over LE.le
-- one lemma about Preserves, from a proof about Monotone
```

For several theorems, such as one about `≤` and one about `<`, name them all: `generalize_decl name := thm1, thm2` looks for one lemma that covers
them. [join.md](join.md) is about that, and about searching a library for such theorems.

`#generalize` shows the general form, and `generalize_decl` adds it to the file with its links. A result that breaks a rule
gives an error that says which one, and `generalize_decl (keep)` adds it anyway. Constants are named after `over`. A target is a constant or a term with holes, such as
`(· + · : ℕ → ℕ → ℕ)`. `(name := t)` names the variable, and `⇑f` is the function of a bundled map. In both
commands the kernel checks the general form, and the old declaration as a case of it.

| Replace | Result |
|---|---|
| A type, `ℝ` in `0 ≤ x ^ 2 + 1` | The weakest classes the proof can do with: any strictly ordered ring |
| An operation, `+` in `a + b + c = c + b + a` | Any operation that is commutative and associative |
| A type and its operations | Any type with any operations, and the laws the proof uses |

More examples, checked by CI, are in `scripts/gen/Examples.lean`.

## How it works

### The lemma tool

1. Take the proof term, and walk through it with the constants replaced by variables.
2. When the proof uses a lemma about a replaced constant, that lemma's statement, for the variable, becomes a
   hypothesis. If the replaced constant is a type, the tool first looks for an instance of a class.
3. When a step no longer fits, because it computed with the constant or unfolded it, the whole step becomes
   a hypothesis.
4. For a type, start from the strongest classes it has and weaken them one at a time, as long as no new
   hypothesis appears.

The idea is not new: O. Pons generalized proof terms this way, and Gandhi, Tadipatri and Gowers did it for Lean
([*Automatically Generalizing Proofs and Statements*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.12),
ITP 2025). This is a separate implementation. The tool imports only Lean's own library.

The code is in `Paclib/Tactic/Gen/`: `Core.lean` (the walk), `Decl.lean` (whole declarations and classes) and
`Batch.lean` (`paclib gen`, for many theorems).

### The definition tool

1. **Compare.** Walk through the definitions side by side. Where they agree, keep the text. Where they differ, put a
   variable. The same difference gets the same variable. The tool walks in a few ways, unfolding more or less, and takes the
   result with the fewest variables, and among those the one that keeps the most constants. The kernel checks that each original is a case.
2. **Look for a shared lemma.** Take the lemmas the library has about one of the originals, and generalize each over the
   parts that differ. A lemma counts if it needs no new hypothesis, says more than the definition does, and is really about
   the definition: it must fail for an arbitrary function in its place.
3. **Search.** `paclib common` groups the definitions of a library by shape, with constants left out, and compares those that
   have the same shape. A group is tried if most of the text is shared.

The code is `Common.lean`, `Shared.lean` and `Search.lean` in the same folder.

## How it is tested

**In CI.** `scripts/gen/Examples.lean` has small examples of both tools and of the rules, and Lean fails on the file if an answer changes. `lake build CaseStudies` checks the links between the two circuit
definitions and what the tool wrote for them.

**On files not seen before**, twice, each time with a bar that was written down first:

**In short.** The first version, without the rules, **missed its bar**: 13 of 30 general lemmas were worth stating. With
the rules, on files not seen before, the tools **pass**: 23 of 30 general lemmas, and 21 of 30 general definitions, which is
one more than needed. In all of Mathlib, the search finds 47 general definitions that cover two or more definitions.

The details are in the sections from [the first bar](#the-first-bar) on, and the results that were read are in [generalize-sample.md](generalize-sample.md), [generalize-sample-2.md](generalize-sample-2.md) and
[generalize-definitions.md](generalize-definitions.md).

## What it can't do yet

- For lemmas, the tool generalizes what it is told to. It does not choose the constants. For definitions, `paclib common` does the choosing. The definitions trial found a cheap way to find candidates: count an operation that comes from an instance, such as the `≤` of an order, as a variable. `Monotone` and `StrictMono` then match by renaming alone, and Mathlib has 113 more groups of matching definitions ([D1.md](D1.md)).
- Definitions must be written in the same way to be compared. Two that say the same thing differently, such as the two
  projects' circuits, are not found.
- A shared lemma is looked for among the lemmas the library has. If there is none yet, the group is dropped, even if
  one could be proved. This happened to refutations and to "computed at cost at most `s`" in crypto-notes, where the shared lemmas were then
  proved by hand.
- Inductive types with several constructors are not compared.
- Two general definitions of the same originals get in each other's way. Name one, or undo the first before trying a second.
- The rules are simple tests. A person still has to read what goes into the library.
- It takes the proof as it is. Another proof of the same theorem could need fewer hypotheses.
- `paclib gen` does not weaken the classes of a type that is a variable already. Since 2026-12-30 `#generalize THM over R` does it for a type variable `R`, and `scripts/gen/classes.py find`
  for a library ([weaker-classes.md](weaker-classes.md)).
- `ℕ` as a type is usually stuck, because the exponents and numerals of a statement are in `ℕ` too.
- Names of hypotheses come from the lemmas they replace (`h_mem_Icc`).

## What it has been used for

**First use: circuits.** The VP ≠ VNP proofs of Anthropic and OpenAI define a circuit differently: in what is free, what costs a gate, and whether there is subtraction. Both are cases of `Paclib.StraightLine` (`Paclib/Computability/Circuit/Basic.lean`), and `CaseStudies/VPVNP/Links.lean` proves that they agree up to a factor of about 5 in size. That one was written by hand. Anthropic's proof also defines a circuit twice, once in the statement and once in the proof, and the tool finds the common definition of those two by itself. It finds none that covers OpenAI's too, because that is written in another way. Details are in [the section on the two proofs](#the-two-vp--vnp-proofs).

**Second use: the crypto-notes library** (2026-12-27). Four general definitions cover 24 of its definitions and four of Mathlib's: `IsDerivationOf` (refutations and proofs), `ReducibleBy` (reductions and decidable problems), `HasCostLE` (computed at cost at most `s`) and `ExpandsOn` (expansion). What went in, what did not and why is in [crypto-notes.md](crypto-notes.md) §3.

**Third use: CSLib and formal-conjectures** (2026-12-27). Two general definitions cover 12 of CSLib's definitions, two of formal-conjectures' and three of Mathlib's. `Relation.Square` is behind confluence, commutation and simulation, and `leastCard` is behind cofinality, the rank of a submodule and the density of a space ([cslib-formal-conjectures.md](cslib-formal-conjectures.md) §1).

## The two VP ≠ VNP proofs

The two circuit definitions are copied, with their licences, into `CaseStudies/VPVNP/`.

| | Free | Costs a gate | Gates |
|---|---|---|---|
| Anthropic's `Statement.Computes` | nothing | variables, constants | `+`, `*` |
| OpenAI's `Valiant.Project.Computes` | variables, constants | nothing | `+`, `-`, `*` |

So subtraction is one difference. The other is that inputs cost a gate in the first and nothing in the second.

**What the tool wrote** (`Generalized.lean`). Anthropic's proof defines a circuit twice: `Statement.Computes` in the
statement, and `Nc.Computes`, through `Nc.IsStep`, in the proof. The tool writes the definition that covers both, and
finds the lemma `Nc.Computes.mono` (more gates are allowed) for both.

**What was written by hand, after reading those.** The tool finds no definition
that covers Anthropic's and OpenAI's circuits, because they are written differently: a list with inputs as gates, and a
table with free inputs. The one that covers them is `Paclib.StraightLine free leaf gate s f`
(`Paclib/Computability/Circuit/Basic.lean`), with three variables: what is free, what a gate can hold by itself, and
what a gate can make. `Links.lean` proves that

- each project's definition is `StraightLine` at its own three values;
- a circuit of Anthropic's kind with `s` gates is one of OpenAI's kind with `s` gates;
- a circuit of OpenAI's kind with `s` gates gives one of Anthropic's kind with at most `5 * s + 1`.

So both projects agree on which families of polynomials have circuits of polynomial size.

## On paclib's own lemmas

All 27 lemmas of the `Lemmas` library have at least one general version. This has no bar, since the tool had been tried on
them during development. The clearest gain is with the real numbers: 21 of the lemmas mention `ℝ`, and
**17 of those hold with no new hypothesis for a more general type**, such as any ordered ring. For example,
`neg_nonneg_of_neg` holds in any group with an order that respects addition. Since then these lemmas have been put in general form
([exact-rule.md](exact-rule.md)).

On 2026-12-29 the tool ran on all 1,174 theorems that paclib had by then. 16 lemmas are more general since. See
[existing-tools.md](existing-tools.md), which also lists what the tool misses.

## On the crypto-notes library

On 2026-12-27 the definition tool was run on the 18 families of [crypto-notes.md](crypto-notes.md) §3. Four general
definitions went into paclib. The run changed the tool in two ways:

- **One variable for a whole rule.** Resolution infers with `Infers Φ`, where `Φ` is the formula to refute. The tool compared
  `Infers` and `Φ` one by one and lost the common part. It now also tries one variable for all of `Infers Φ`.
- **Types with two names.** `Clause V` is an abbreviation of `List (Literal V)`. The tool now sees that they are one type.

With both, it writes "a derivation that contains the contradiction" from the refutations of six proof systems. On `Mathlib.Order` the
changed tool keeps the same 13 groups as before.

## The first bar

Written on 2026-12-26 and committed (`3ed75bd`) before the run it applies to (SPEC §10.3).

**Sample.** 24 Mathlib files picked at random (`batch.py run --sample 1 24 --limit 5`), at most five
theorems from each. The tool was developed on another random sample (seed 0) and had not been run on
these files. It tries each constant of a theorem's statement on its own.

**What counts.** The kernel checks every general theorem, and the old theorem as a case of it. An attempt is
`general` if that works and the proof is not just one of the new hypotheses.

| | Measure | Bar | On the development files |
|---|---|---|---|
| 1 | Attempts whose result the kernel rejects | at most 1% | 0 of 387 |
| 2 | Theorems with at least one `general` result | at least 60% | 35 of 52 (67%) |
| 3 | Of 30 `general` results picked at random, those worth stating | at least half | not measured |

For 3, a result is **worth stating** if each new hypothesis is a plain property of the replaced constant, or
if there is none. It is not if a hypothesis is most of the theorem again, or is a step of the proof that says
nothing by itself. Claude judges this by reading, and the 30 results are published with their marks.
The tool passes if all three hold.

(Corrected after the run: the committed version said 0 of 424, which counted a leftover output file twice.)

## The first result: FAIL

| | Measure | Bar | Held-out files | |
|---|---|---|---|---|
| 1 | Rejected by the kernel | at most 1% | 6 of 716 (0.8%) | pass |
| 2 | Theorems with a `general` result | at least 60% | 69 of 105 (66%) | pass |
| 3 | Worth stating | at least half | 13 of 30 (43%) | **fail** |

One of the 24 files has no theorem that the tool could try. The 30 results and their marks are in
[generalize-sample.md](generalize-sample.md). One more could be counted by the letter of the bar, which makes 14 and
does not change the outcome.

| Replaced | Attempts | general | trivial | stuck | rejected |
|---|---|---|---|---|---|
| A type | 204 | 81 (40%) | 68 (33%) | 54 (26%) | 1 |
| Another constant | 512 | 258 (50%) | 162 (32%) | 87 (17%) | 5 |

*Trivial* means that the proof is just one of the new hypotheses. *Stuck* means that there is no general
theorem. In the cases looked at, a definition usually unfolds past the replaced constant.

**Why results are not worth stating.** Of the 17, 11 have a hypothesis that is the theorem again in another form,
such as the same fact for `Set` instead of `Finset`. In those the original is a short consequence of a
neighbour, so there is little to generalize. In 5, a hypothesis is a step of the proof with no meaning of its own. The last
one replaced a proof by a variable.

**The six rejected attempts** all come from one theorem (`CompactlyGenerated.isoEquivHomeo_symm_apply`). A
hypothesis was stated for all `X` and `Y` while a map between them stayed fixed. This was fixed after the
run, and that file now has no rejections. The numbers above are from before the fix.

## The second bar: with the rules

The project owner's rules (2026-12-27, SPEC §9.4) are now in the tool. This bar was written on 2026-12-27 and
committed before the runs it applies to.

**Lemmas.** 24 more Mathlib files picked at random (`--sample 2 24 --limit 5`), none of them in the earlier samples.
A result counts as `general` only if it passes the rules. The limit for "nearly the theorem" was chosen on the 30 marked
results above, where 12 are left and 11 of those are worth stating.

**Definitions.** All of Mathlib outside `Mathlib.Order`, on which the search was developed (there: 26 groups, 13
kept). `paclib common` finds the groups and keeps those that pass the rules.

| | Measure | Bar |
|---|---|---|
| 1 | Lemmas: attempts whose result the kernel rejects | at most 1% |
| 2 | Lemmas: theorems with at least one `general` result | at least 30% (earlier files: 42% and 41%) |
| 3 | Lemmas: of 30 `general` results picked at random, those worth stating (as above) | at least half |
| 4 | Definitions: groups kept | at least 20 |
| 5 | Definitions: of 30 kept groups picked at random (or all, if fewer), those worth stating | at least two thirds |

For 5, a group is **worth stating** if its general definition is a notion a person could name, and at least one of
the lemmas shown for it is about that notion. Claude judges both by reading, and the marks are published.

## The second result: PASS

| | Measure | Bar | Result | |
|---|---|---|---|---|
| 1 | Lemmas: rejected by the kernel | at most 1% | 0 of 756 | pass |
| 2 | Lemmas: theorems with a `general` result | at least 30% | 43 of 101 (43%) | pass |
| 3 | Lemmas: worth stating | at least half | 23 of 30 (77%) | pass |
| 4 | Definitions: groups kept | at least 20 | 34 | pass |
| 5 | Definitions: worth stating | at least two thirds | 21 of 30 (70%) | pass, by one |

The marks are in [generalize-sample-2.md](generalize-sample-2.md) and
[generalize-definitions.md](generalize-definitions.md), with the statements. Claude wrote the tool and also gave the marks,
and measure 5 passes by one, so a second reader could turn it into a fail.

**The rules cost results.** They drop 230 of the 368 correct general lemmas. The first version had one for 66% of theorems
(on other files), and this one for 43%.

**The definition search** looked at 36,180 definitions in 9 minutes. 3,496 shapes are shared by two or more. It compared
definitions in 267 groups, got an answer for 264, and found no shared lemma in 230 of them.

**What is still wrong in the definitions.** Of the 9 that are not worth stating, 5 have a general definition that is only a
formula or something Mathlib can already write, 2 (numbers 27 and 30) are one of the originals again, 1 joins two
formulas that only look alike (`b₂` and `b₆` of an elliptic curve), and 1 covers two tree operations with a variable that no one would name.

**Changed after the run.** One lemma result replaced the text of a default tactic (`foo._auto_1`). The tool no longer
tries those. The numbers above are from before the change.

## Running it

```sh
lake build paclib
python3 scripts/gen/batch.py run --out OUT --limit 5 --sample 2 24   # the second held-out run: 2 minutes, 2 jobs
python3 scripts/gen/batch.py report OUT --show general               # the statements
lake env lean scripts/gen/Examples.lean

# definitions that are cases of one: about a minute for this folder, 9 minutes and 7 GB for the rest of Mathlib
lake env lean --run scripts/gen/Twins.lean twins.txt   # optional: pairs that `to_additive` made
lake env .lake/build/bin/paclib common --out FILE --twins twins.txt --jobs 3 --root Mathlib Mathlib.Order
```
