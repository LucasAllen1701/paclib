# The generalization tools

Two kinds of generalization, both as the project owner described them (2026-12-26):

- **Definitions.** Constants become variables. The old definition is the new one at those constants.
- **Lemmas.** Start from the proof. Constants become variables, and the properties of those constants that
  the proof uses become new hypotheses.

**In short.** Both work on the circuit definitions of the two VP ≠ VNP proofs, and those two definitions are cases
of one. On Mathlib files the tool had not seen, it **misses its bar**: it finds a general version of 66% of
theorems, and what it finds is correct, but fewer than half of the results are worth stating.

## Using them

```lean
import Paclib.Tactic.Gen

theorem le_of_mem {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Icc a b) : a ≤ b := by
  rw [Set.mem_Icc] at h; exact h.1.trans h.2

#generalize le_of_mem over Set.Icc
-- (icc : α → α → Set α) (h_mem_Icc : ∀ {a b x : α}, x ∈ icc a b ↔ a ≤ x ∧ x ≤ b) … (h : x ∈ icc a b) : a ≤ b
```

`#generalize d over t₁, t₂` shows the general form. `generalize_decl new := d over t₁, t₂` adds it to the file,
and for a definition also the equation `new.eq_old`. A target is a constant or a term with holes, such as
`(· + · : ℕ → ℕ → ℕ)`. `(name := t)` names the variable, and `⇑f` is the function of a bundled map. In both
commands the kernel checks the general form, and the old declaration as a case of it.

| Replace | Result |
|---|---|
| A type, `ℝ` in `0 ≤ x ^ 2 + 1` | The weakest classes the proof can do with: any strictly ordered ring |
| An operation, `+` in `a + b + c = c + b + a` | Any operation that is commutative and associative |
| A type and its operations | Any type with any operations, and the laws the proof uses |
| `≤` in `Monotone` | `Preserves` of SPEC §9.2 |

More examples, checked by CI, are in `scripts/gen/Examples.lean`.

## How the lemma tool works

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

## The two VP ≠ VNP proofs

The two circuit definitions are copied, with their licences, into `CaseStudies/VPVNP/`.

| | Free | Costs a gate | Gates |
|---|---|---|---|
| Anthropic's `Statement.Computes` | nothing | variables, constants | `+`, `*` |
| OpenAI's `Valiant.Project.Computes` | variables, constants | nothing | `+`, `-`, `*` |

So subtraction is one difference. The other is that inputs cost a gate in the first and nothing in the second.

**What the tool wrote** (`Generalized.lean`). Both definitions become definitions about any type with any
operations, and the old ones come back by `rfl`. Of Anthropic's lemmas:

- `Computes.mono` (more gates are allowed) and `Computes.join` (two circuits side by side) need no
  hypothesis on the operations.
- `Computes.map` holds for any function that respects the two operations, the variables and the constants.
- `Computes.rename` generalizes too, but one of its hypotheses is a step of the proof, so it is left out.

**What was written by hand, after reading those.** The tool generalizes each definition by itself. It does
not see that the two results are cases of one. That definition is `Paclib.StraightLine free leaf gate s f`
(`Paclib/Computability/Circuit/Basic.lean`), with three variables: what is free, what a gate can hold by itself, and
what a gate can make. `Links.lean` proves that

- each project's definition is `StraightLine` at its own three values;
- a circuit of Anthropic's kind with `s` gates is one of OpenAI's kind with `s` gates;
- a circuit of OpenAI's kind with `s` gates gives one of Anthropic's kind with at most `5 * s + 1`.

So both projects agree on which families of polynomials have circuits of polynomial size.

## The bar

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

## The result: FAIL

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

## On paclib's own lemmas

All 27 lemmas of the `Lemmas` library have at least one general version. This has no bar, since the tool had been tried on
them during development. The clearest gain is with the real numbers: 21 of the lemmas mention `ℝ`, and
**17 of those hold with no new hypothesis for a more general type**, such as any ordered ring. For example,
`neg_nonneg_of_neg` holds in any ring with an order that respects addition. The library has not been changed.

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

## Limits

- The tool generalizes what it is told to. It does not choose the constants, and it does not merge two general
  forms into one.
- It takes the proof as it is. Another proof of the same theorem could need fewer hypotheses.
- `ℕ` as a type is usually stuck, because the exponents and numerals of a statement are in `ℕ` too.
- Names of hypotheses come from the lemmas they replace (`h_mem_Icc`).

## Running it

```sh
lake build paclib
python3 scripts/gen/batch.py run --out OUT --limit 5 --sample 1 24   # the held-out run: 3.5 minutes, 4 jobs
python3 scripts/gen/batch.py report OUT --show general               # the statements
lake env lean scripts/gen/Examples.lean
```
