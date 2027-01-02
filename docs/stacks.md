# The Stacks project

Row 13 of [corpora.md](corpora.md) §1 is AxiomMath's formalization of the [Stacks project](https://stacks.math.columbia.edu/), an open reference
work on algebraic geometry and the algebra below it ([AxiomMath/Stacks](https://github.com/AxiomMath/Stacks), commit `d759079`). This page says what paclib
took from it, how it was chosen, and what is left. There is one small batch so far, of 2026-12-29: ideals, localization and Nakayama's lemma. No
definition was taken.

The repository has two parts. `StacksCore` (441 files, 37k lines) was reviewed by people and is written to Mathlib's standards. `StacksFrontier` has
the other 18.5 million lines. AI agents wrote it, and its README says that this is where review is most needed. paclib starts with `StacksCore`.

| | First batch |
|---|---|
| Lemmas adapted from `StacksCore` | 47 |
| Helper lemmas of paclib's own | 5 |
| Additive forms | 1 |
| **In paclib** | **53**, in 16 files, 14 of them new |

## 1. Credit

Both parts are under the Apache 2.0 licence, as paclib is. The files of `StacksCore` have no copyright header, and the repository has no `NOTICE` file. The headers of
paclib's files name the repository and the commit, and each docstring gives the original name and the tag of the Stacks project, where there is one.
The text of the Stacks project itself is under the GNU Free Documentation License. The docstrings are written for paclib and do not copy it.

## 2. How the lemmas were chosen

Six in ten of paclib's results were not linked to any other in the [graph](graph.md), so this batch was picked for lemmas that use each other: 42 of the 52
(without the additive form) are linked to another, and 25 are in one piece. The aim of that piece is three forms of
Nakayama's lemma after localizing, tags 00DV (5), 00DV (7) and 0GLX, together with what they need. The rest is about the same objects: when an ideal is in
the Jacobson radical, when a ring is local, and when the spectrum of a ring is connected.

Stacks is on Lean 4.37.0 and paclib on 4.36.0, so the lemmas were adapted and proved again in paclib. Stacks itself was not built.

**General form.** `StacksCore` states most lemmas generally already. The larger changes:

| Lemma | There | Here |
|---|---|---|
| `Submodule.exists_sub_mem_and_forall_smul_mem`, the core of tag 0GLX | about spans in localizations | about elements only: if each `m` has a `t ∈ S` with `t • m ∈ I • M + K`, then one `r ∈ S + I` moves all of `M` into `K` |
| `Submodule.exists_mem_forall_smul_mem` | a finite module that is zero after localizing | any submodule in place of zero, over a commutative semiring |
| the three lemmas in `RingTheory/Support` | commutative rings, one chosen localization | commutative semirings, any localization |
| `IsLocalizedModule.isUnit_algebraMap_end` | the module `LocalizedModule S M` | any localization of `M` at `S` |
| `smul_coe_subset_coe_iff` | ideals | subgroups of any kind, with an additive form |
| `Ideal.isLocalHom_mk_iff`, tag 0AME | one direction | both directions |
| `PrimeSpectrum.exists_mem_basicOpen_disjoint` | an ideal | any set, and the element is in the set |
| `Submodule.mkQ_comp_eq_zero_iff` | the inclusion of a submodule | any linear map |

**No new definition.** Stacks defines `S + I` for a submonoid `S` and an ideal `I` (`Submonoid.addIdeal`). Here a statement says `∃ s ∈ S, r - s ∈ I` instead,
and a proof that needs the submonoid uses the preimage of the image of `S` in `R ⧸ I`.

**Another proof.** Stacks proves tag 0GLX by localizing at `S + I`. Here it comes from the monic polynomial that Mathlib has for a linear map with range in `I • M`:
its value at `t ∈ S` is again in `S + I`. This is `Polynomial.Monic.eval_mem`.

**Checks.** The [review check](review-check.md) ran `exact?` on every lemma, with Mathlib and with paclib, and proved none of them. All proofs use only Lean's three
standard axioms and are in H-form. They were written that way by hand, so this batch says nothing about the H-form tool.

**Names.** The naming tool was overruled for 28 of the 53. The pull request lists them.

## 3. What is not in paclib

**Cases of one Mathlib theorem.**

| Stacks | Mathlib |
|---|---|
| `Submodule.localized'_comap_restrictScalars`, `localized'_surjective` | `Submodule.localized'gi` with `GaloisInsertion.l_u_eq` and `l_surjective` |
| `smul_eq_zero_of_mem_annihilator` | `Module.mem_annihilator` |
| `LocalizedModule.mk_cancel'` | `LocalizedModule.mk_cancel` |
| `Submodule.image_toLocalizedQuotient'` | `Submodule.toLocalizedQuotient'_mk`; true by definition |
| `IsLocalization.Away.quotient_span_singleton_of_isIdempotentElem` | `IsLocalization.Away.quotient_of_isIdempotentElem`, for `1 - e` |

**Covered by a lemma of this batch.** The versions of tags 00DV (5), 00DV (7) and 0GLX for the module `LocalizedModule`, `Ideal.exists_add_mem_notMem'`, and the five lemmas
about `Submonoid.addIdeal`. Private helper lemmas became steps of the proofs that use them.

**Definitions.** `Submonoid.addIdeal`, `IsLocalization.quotientEquiv` and `IsLocalization.Away.quotientAlgEquiv`.

## 4. What is next

In `StacksCore`, in about this order:

* cyclic groups, minors of matrices, norm and trace, and quadratic extensions
* localization as a colimit, filtrations of finite modules, and tensor products of families
* simple rings and the Skolem–Noether theorem, and field theory
* homological algebra, category theory and topology, which are about half of the files
