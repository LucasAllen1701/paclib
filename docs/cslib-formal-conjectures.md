# CSLib and formal-conjectures: first batch

Rows 2 and 3 of [corpora.md](corpora.md) §1 are [CSLib](https://github.com/leanprover/cslib) (tag `v4.36.0`, commit `22b3963`) and the folder
`FormalConjecturesForMathlib` of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `d3dbc6f`). Both are under
the Apache 2.0 licence and on paclib's versions of Lean and Mathlib. This page says what paclib took from them on 2026-12-27, how it was
chosen, and what is left. It covers definitions and basic lemmas. The conjectures themselves are not touched.

| | |
|---|---|
| Built | both, in full, on the test machine |
| In paclib now | two general definitions with their links (§1), and 121 lemmas (§2, §3) |

The headers of the files name the authors of the originals, and each docstring gives the original name. No comments were copied from
formal-conjectures, because its README says that some of its text has another licence.

## 1. Two general definitions

Both were written by hand, and both follow the rules of SPEC §9.4: a general definition covers two or more definitions, and at least one useful lemma is
proved once for all of them.

| General definition | Covers | Proved once |
|---|---|---|
| `Relation.Square r s s' r'`: whenever `r x y` and `s x z`, there is `w` with `s' y w` and `r' z w` (`Paclib/Logic/Relation/Square.lean`) | twelve definitions of CSLib: `DiamondCommute`, `Diamond`, `Commute`, `Confluent`, `SemiCommute`, `SemiConfluent`, `LocallyCommute`, `LocallyConfluent`, `StronglyCommute`, `StronglyConfluent`, `IsSimulation`, `IsBisimulation` (two squares); Mathlib's `Relation.Fibration` | pasting squares, unions, from one step to many, strong confluence gives confluence, Newman's lemma, a simulation reflects termination |
| `leastCard p`: the least cardinality of a set with the property `p` (`Paclib/SetTheory/Cardinal/LeastCard.lean`) | Mathlib's `Order.cof` and `Submodule.spanRank`; formal-conjectures' `density` and `networkWeight`, which add `ℵ₀` | when it is at most `c`, at least `c`, zero or countable; how a map between sets compares two of them |

The links are in `CaseStudies/CSLib/Squares.lean` and `CaseStudies/LeastCard/Links.lean`, which are part of the build. The same files prove some of
the theorems of CSLib, Mathlib and formal-conjectures again, each from a shared lemma. For example, "simulations compose" and "two squares side by side make a square"
are one lemma.

**Groups that are not in paclib.** These definitions also come back in more than one form. None of them has a general definition yet.

* CSLib defines the class of an element under an equivalence three times (`eqvCls`).
* CSLib's definitions for PAC learning.
* formal-conjectures has a homomorphism density for graphs and one for directed graphs, and it has sets with distinct subset sums and sets with
  distinct subset products. The second pair is the `to_additive` pattern.

## 2. How the lemmas were chosen

A lemma was a candidate if it is public and its statement mentions only Lean and Mathlib. We read all candidates, put the ones worth having in
general form (SPEC §9.1), and ran `exact?` on them, first with Mathlib and then with paclib.

| | CSLib | formal-conjectures |
|---|---|---|
| Candidates | 105 | 177 |
| **In paclib** | **45** | **64** |

The rest are proved by `exact?`, or are cases of one Mathlib theorem, or are in paclib or Mathlib already, or say nothing general (such as the value of one
particular prime), or are left for later. §4 lists them.

The twelve lemmas on regular languages (§3) came on top of these, because in CSLib they are about its own automata.

**General form.** About 30 of the 64 lemmas from formal-conjectures hold more widely than they are stated there, and the docstring says so ("there for …").
Examples:

| Lemma | There | Here |
|---|---|---|
| `Int.exists_mem_Icc_eq`, the discrete intermediate value theorem | steps of at most 1 both ways | only the steps up are bounded |
| `SimpleGraph.cliqueNum_lt_iff` | one direction, for triangles | an equivalence, for every size |
| `Finset.filter_subset_powersetCard_card_add` | sets with one more element | sets with `k` more elements |
| `SimpleGraph.IsTree.induce_insert` | finite sets of vertices | any set |
| `Nat.exists_one_div_add_one_div_eq_iff` | over `ℚ` | any field of characteristic 0 |

**Names.** The naming tool gives the names. For about 60 of the 121 lemmas it was overruled, because its name is too long, says too little (`Language.eq_kstar`), reads
as a different statement (`Language.sub_one_mul`), or goes against a habit of Mathlib. The review report in the pull request lists them.

**Proofs.** The proofs are adapted from the originals and are in H-form. All of them use only Lean's three standard axioms.

## 3. Regular languages

Mathlib proves the Myhill–Nerode theorem: a language is regular if and only if it has finitely many left quotients. It has the closure under
complement, union, intersection and reversal, but not under product and star. CSLib has those, by constructions on automata.

`Paclib/Computability/MyhillNerode.lean` proves them from left quotients, with Brzozowski's rules (`Language.leftQuotient_mul` and `Language.leftQuotient_kstar`). No
automaton is built. The file has:

* finite languages, `⊤`, finite unions and intersections, products, stars, and preimages under homomorphisms;
* one half of Kleene's theorem: the language of a regular expression is regular (`RegularExpression.isRegular_matches'`);
* a language is regular if and only if a homomorphism to a finite monoid recognizes it (`Language.isRegular_iff_exists_monoidHom`).

The other half of Kleene's theorem (CSLib's `iff_regex`) is left for later.

## 4. What is not in paclib

**Proved by `exact?` from Mathlib.**

| Lemma | Proof |
|---|---|
| CSLib `swap_le_iff_le_swap` | a term that uses no theorem |
| `Part.get_eq_get` | `Part.eq_of_mem` |
| `map_re_smul`, `map_im_smul` | `Matrix.map_id'` |
| `Set.mul_mem_smul_set`, and its additive version | `Set.smul_mem_smul_set_iff` |
| `lt_finRotate_of_ne_last` | `lt_finRotate_iff_ne_last` |
| `Finset.tendsto_card_atTop` | `Filter.tendsto_card_atTop_atTop` |

All but the first are from formal-conjectures. Eight of the lemmas in paclib timed out, which counts as not proved: `PFunctor.ext`, `Real.sigmoid_sub_log`,
`MvPolynomial.eval_uniqueAlgEquiv`, `PowerSeries.coeff_subst_eq_sum_range`, `Multipliable.tendsto_tprod_one`, `Summable.tendsto_tsum_zero`,
`SimpleGraph.Walk.IsPath.eq_of_mem_edges` and `summable_div_pow` (which is an older lemma of paclib in general form).

**Cases of one Mathlib theorem**, or the same by definition.

* CSLib: `append_comp_castAdd` and `append_comp_natAdd` (`Fin.append_left`, `Fin.append_right`), `eq_nil_ofIsEmpty` (`Subsingleton.elim`), `comp_self_le`,
  `mem_biInf`, `mem_biSup`, `mem_singleton`, `mem_sub_one`, `le_one_iff_eq`, `eval_mono`, `Id.pure_injective`, `WellFounded.ofTransGen`, `iInter_eq_sInf_image`,
  `eventually_mul_log2_le`, and most of the order relations between `ReflGen`, `TransGen`, `SymmGen`, `EqvGen` and `Join`.
* formal-conjectures: `dom_of_apply_eq_none` (`StateTransition.mem_eval`), `eval_eq_eval` (`StateTransition.reaches_eval`), the chromatic number against "not colourable",
  `diam_eq_zero_of_subsingleton` (`SimpleGraph.nontrivial_of_diam_ne_zero`), `card_lt_card_iff_of_subset`, `closedInterior_nonempty`, real and imaginary parts of sums of
  matrices, the lemmas on `a ∣ b + a * b`, the bases of `cofinite` (from `Filter.cofinite_eq_atTop`, which is in paclib), `Nat.ncard_Iio`,
  `card_edgeFinset_completeGraph` and `Nat.Prime.squarefree`.

**Already there.** paclib has `append_update_left` and `append_update_right` (as `Fin.update_append_castAdd` and `Fin.update_append_natAdd`), and Mathlib has
`chromaticNumber_congr`.

**Left for later**, because each rests on a longer development or needs a decision:

* CSLib: the converse of Kleene's theorem, Ramsey's theorem for infinite graphs, and the syntactic monoid.
* formal-conjectures: the Sylvester–Gallai theorem, the antichain of products of powers of 2 and 3, induced trees and girth, the pair on `fderiv` and the right derivative,
  the number of digits, partitions into two parts, the series over primes, and the Mycielski graph.

## 5. What is next in these two

* The definitions of each library and the lemmas about them. CSLib has 1,573 definitions, among them automata, transition systems and the multitape machine `MultiTapeTM`. SPEC
  §9.1 leaves open where such definitions would go.
* In formal-conjectures, the 232 solved problems and 214 textbook facts that have a proof. Check them with `#print axioms` first ([corpora.md](corpora.md) §2).
