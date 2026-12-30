# gln, the Langlands correspondence for `GL_n`

Row 15 of [corpora.md](corpora.md) §1 is the folder `ForMathlib` of [constantterm/gln](https://github.com/constantterm/gln), commit `9924a35`.
This page says what paclib took from it, how it was chosen, and what is left. There is one small batch so far, of 2026-12-30: indices of subgroups,
finitely generated groups and Herbrand quotients. No definition was taken from gln.

| | First batch |
|---|---|
| Lemmas adapted from gln | 28 |
| Helper lemmas of paclib's own | 11, and the additive form of one of them |
| **In paclib** | **40**, in 8 files, 4 of them new |

## 1. How far to trust it

The author is anonymous, the README claims some of the hardest open theorems in number theory, and nobody we know of has checked the proofs
([corpora.md](corpora.md), §2). So:

* **No proof of gln was built or run for this batch.** The files were only read.
* **Every lemma is proved again in paclib**, from Mathlib and other lemmas of paclib. None of them depends on anything in gln, so it does not matter for them whether gln's
  large theorems are right.

## 2. Credit

gln is under the Apache 2.0 licence, as paclib is. The headers of paclib's files name the repository and the commit, and each docstring gives the original name.

**Part of `ForMathlib` seems to come from abc-lean, and gln does not say so.** Of the about 9,400 theorem names in the folder, 2,971 are also in Anthropic's
[abc-lean](tau-ceti-abc-lean.md), and 347 of these theorems have the same text for at least their first 300 characters. The README, the `LICENSE` file and `ForMathlib` do not mention abc-lean, and
there is no `NOTICE` file. The comparison does not show which of the two had a lemma first, or whether both have it from a third place. It has two consequences for paclib:

* The shared names are in the folders on linear algebra, valuations, fields, polynomials, number fields and topology, among others. A lemma from there has to be looked up in abc-lean first. If it is
  there, it gets abc-lean's credit, and it may be in paclib already.
* This batch comes from `ForMathlib/GroupTheory`, which shares no name with abc-lean.

## 3. How the lemmas were chosen

The lemmas come from six files of `ForMathlib/GroupTheory`: `RelIndex`, `PowerIndex`, `CharacterExtension`, and `Basic`, `Lattice` and `Permutation` of `HerbrandQuotient`. They
are general, need no definition, and most of them lead to one theorem.

**The main result** is that the Herbrand quotient is multiplicative in short exact sequences (`GroupExtension.relIndex_range_ker_mul`). Two homomorphisms `d : M →* M'`
and `e : M' →* M` with `d ∘ e = 1` and `e ∘ d = 1` have two homology groups, `ker d / range e` and `ker e / range d`, and the Herbrand quotient is the quotient of their orders. Class
field theory uses it for the action of a cyclic group. Mathlib 4.36.0 does not have it. paclib states it as an equation between products of indices, so it needs no definition and no condition that the
orders are finite.

The two sequences are Mathlib's structure `GroupExtension`. At first the theorem had their six properties as hypotheses, and so had four others, which makes ten to twelve hypotheses for each. The bundle search
found this in the third run of the tools ([existing-tools.md](existing-tools.md) §8), and since then each sequence is one argument.

Other results are that finite groups have Herbrand quotient 1, that a homomorphism with a finite kernel and a range of finite index does not change it, that a group with
a finitely generated subgroup of finite index is finitely generated, and that a homomorphism from a normal subgroup to a commutative group with `n`-th roots extends to the whole group, if the quotient is cyclic of order `n` and conjugation does not change the homomorphism.

**General form.** The larger changes:

| Lemma | There | Here |
|---|---|---|
| `GroupExtension.relIndex_range_ker_mul` | a cyclic group acts on three commutative groups | two homomorphisms between possibly different groups, which need not be commutative |
| `MonoidHom.relIndex_range_ker_mul_card` | finite commutative groups, `M = M'` | two groups of any kind |
| `MonoidHom.relIndex_range_ker_mul_relIndex_range` | finitely generated commutative groups with a cyclic action | any groups, if the orders for the first are finite and the range is normal |
| `Subgroup.relIndex_eq_relIndex_inf_ker_mul` | the index of a subgroup of a commutative group | the relative index of two subgroups of any group |
| `MonoidHom.index_range_of_exact`, `Subgroup.relIndex_map_eq_index_range` | the `n`-th power in a commutative group | any homomorphism |
| `Subgroup.fg_of_fg_map_of_fg_inf_ker` | a whole commutative group | a subgroup of any group |
| `Group.fg_of_fg_of_finiteIndex` | commutative groups | any group |
| `Subgroup.relIndex_ne_zero_of_pow_mem` | a finitely generated group | a finitely generated subgroup of any commutative group |
| `MonoidHom.exists_domRestrict_eq_of_isCyclic` | homomorphisms to `ℂˣ`, finite quotient | homomorphisms to any commutative group with the roots that are needed; the quotient may be infinite |
| `Commute.sum_range_pow_mul_mul_pow` | `s ^ n = 1` in a ring | `s ^ n` commutes with `t`, in a semiring |

`scripts/gen/classes.py` then looked for weaker type classes in all seven files. It found that the last two groups `N` and `N'` of the main result need not be commutative. That said nothing new, although an earlier version of this page counted it as a gain:
they were quotients of commutative groups. In the third run of the tools a hint from the generalizer led to a proof for all groups ([existing-tools.md](existing-tools.md) §8).

**Proofs.** All are in H-form. They were written that way by hand, so this batch says nothing about the H-form tool.

**Names.** The naming tool was overruled for 27 of the first 39 names ([naming.md](naming.md)). The pull request lists them with the reasons.

## 4. What is not in paclib

**Cases of Mathlib's theorems.**

| gln | Mathlib |
|---|---|
| `card_ker_mul_card_range` | `Subgroup.card_ker_mul_card_range` |
| `card_mul_relIndex` | `Subgroup.relIndex_mul_card` |
| `index_range_mk_comp` | `Subgroup.index_map` |
| `relIndex_mul_index_sup_and_relIndex_inf_mul` | `Subgroup.relIndex_sup_left` with `Subgroup.relIndex_mul_index`, and `Subgroup.relIndex_inf_mul_relIndex` |
| `card_isConj_mul_card_centralizer` | `Subgroup.card_mul_index` with `Subgroup.index_centralizer_eq_ncard` |
| `powIndex_congr` | `Subgroup.index_map_equiv` |
| `powIndex_pi_int` | `AddSubgroup.index_range_nsmul` |

**Definitions.** `diffMap` and `normMap` (the two homomorphisms of a cyclic action), `cardH0`, `cardH1`, `HasPeriod`, `restrictStable`, `powIndex` and `rangeSubmodule`.

**Left for later.** The Herbrand quotients of lattices and of permutation modules, the orthogonality of characters and the bounds on pairings in `FiniteAbelian`,
`exists_character_extend_of_commGroup`, and additive versions of the new lemmas.

## 5. What is next

* the Herbrand quotient of a lattice with a cyclic action, which is the next step towards class field theory
* finite abelian groups and their characters in `ForMathlib/GroupTheory`
* `Algebra`, `NumberTheory`, `Lie` and `RepresentationTheory`, which also share no names with abc-lean
