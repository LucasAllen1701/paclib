# The crypto-notes library: first batch

The first repository of [corpora.md](corpora.md) §1 is the shared library in note 000017 of
[anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) (commit `a9d52cd`, MIT or CC0). This page says what
paclib took from it, how it was chosen, and what is left. It covers definitions and basic lemmas. The library's main results are not touched.

| | |
|---|---|
| Built | `shared`: 992 of 992 files, no errors, about 15 minutes on the test machine. `common`: 234 of 234 |
| Not built | `block-ciphers`, which also needs note 000018 |
| Read by the scripts | `shared`: 16,087 declarations, of which 13,379 theorems and 2,708 definitions and types |
| In paclib now | five general definitions with their links (§1, §3), and 120 lemmas in 58 modules |

`common` is an older working copy of parts of `shared`, so nothing was taken from it.

## 1. One definition for proofs and circuits

The library defines `ProofSystems.Derivation Infers l`: `l` is a list in which every entry is inferred from earlier ones, and
`Infers` is any relation. It uses it for resolution, resolution over parities, cutting planes, Lovász–Schrijver, polynomial calculus
and Frege systems. A circuit is the same thing: a gate is "inferred" from the values it reads. So the definition covers both,
and it passes the test that a generalized definition should cover at least two existing ones.

`Paclib.IsDerivation` (`Paclib/Logic/Derivation/Basic.lean`) is that definition, with the general lemmas proved once. The links, all
proved, are:

| Existing definition | Link | File |
|---|---|---|
| the library's `ProofSystems.Derivation` | `derivation_iff` | `CaseStudies/CryptoNotes/Links.lean` |
| `Paclib.StraightLine`, which covers the circuits of the two VP ≠ VNP proofs | `straightLine_iff` | `Paclib/Computability/Circuit/Derivation.lean` |
| the library's Boolean circuits, for every set of gates and any number of outputs | `mapInSize_iff` | `CaseStudies/CryptoNotes/Links.lean` |
| its circuits with gates of two arguments | `inSize_binary_iff`, by way of `StraightLine` | the same |
| its arithmetic circuits | `arithCircuit_iff` | the same |

`arithCircuit_iff_openAI` goes further: over polynomials, the library's arithmetic circuits are exactly the circuits of OpenAI's
VP ≠ VNP proof, with the same number of gates.

`StraightLine` and the "any set of gates" circuits do not cover each other. `StraightLine` has gates of two arguments over any type of values, and
the library's circuits have gates of any arity over `Bool`. `IsDerivation` covers both.

## 2. The lemmas

**How they were chosen.** 1,484 public theorems of `shared` have statements that mention only Lean and Mathlib. We took the 135
that at least two *other* files of the library use. That cut is ours: 391 are used by at least one other file, and 52 by at least three.

| | Lemmas |
|---|---|
| Chosen | 135 |
| The same statement as another one (`invSqrtTwo_mul_self`) | 1 |
| Proved by `exact?` from Mathlib alone, so not in paclib (SPEC §9.1) | 11 |
| A case of one Mathlib theorem that `exact?` missed (SPEC §9.1) | 5 |
| Left for later | 2 |
| **In paclib** | **116** |

Six more came with them because a proof uses them, which made 122 (two are out since, see below): `YoungDiagram.succ_mul_succ_le_card`,
`Matrix.IsHermitian.cfc_mul_eq_mul_cfc` and `Matrix.IsHermitian.cfc_mul_self` from the library, and three new ones,
`Matrix.continuousOn_spectrum`, `Matrix.IsHermitian.exists_polynomial_cfc` and `Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal`.
`exact?` proves none of the six.

**Where they are.** Each lemma is at the path of the last Mathlib module that its statement or its proof needs. `Home.lean` finds the
module; for a few lemmas we chose between two modules neither of which imports the other. Each docstring gives the original name.

**Proofs.** The library is on Lean 4.34.1, so everything was ported to 4.36.0. Where a shorter proof from Mathlib was found it
replaces the original. The search was by hand plus a run of nine standard tactics on every statement, so "shortest" means the shortest found.
On 2026-12-27 the proofs were put into H-form (SPEC §9.1), which made some of them longer.
All of them use only Lean's three standard axioms.

**Statements that changed.**

* `Matrix.cfc_sub`, `cfc_mul` and `cfc_const_mul` no longer assume that the matrix is Hermitian.
* `MeasureTheory.integral_comp_affine` no longer assumes that the function is measurable or that `a ≠ 0`.
* On 2026-12-27 the generalizer found that eight of them hold beyond `ℝ`, `ℂ` and `Bool`, with no new hypothesis. They are now stated that way:
  `two_le_natCast_card`, `one_div_natCast_le_one_div_natCast_right`, `Fintype.sum_univ_sq_sub`, `one_sub_sum_le_prod_one_sub`,
  `Matrix.conjTranspose_submatrix_mul_submatrix`, `sum_sumElim`, and `sq_div_two_mul_div_four` and `two_mul_sq_mul_div_mul`, which were in the
  namespace `Real`. `CaseStudies/A4/OldStatements.lean` proves the old statements from them.
* Types in `Type` are now in `Type*`.
* `Submodule.finrank_map_of_injective` holds since 2026-12-29 for modules over any semiring, in place of vector spaces.
* Lemmas in the library's own namespaces (`Complexity`, `PermGroups`, `Cryptography`, `Law`, `Shared.Quantum`) moved to the
  namespace of what they are about. `sum_oneQubit` is now `sum_funUnique`.

**Proved by `exact?`.**

| Lemma | Proof |
|---|---|
| `Finsupp.sum_id_add` | `Finsupp.sum_add_index' (congrFun rfl) fun a b₁ => congrFun rfl` |
| `IsStarProjection.of_isHermitian` | `{ isIdempotentElem := h_1, isSelfAdjoint := h }` |
| `Matrix.conjTranspose_mul_self_eq_one_iff_cols` | `Iff.symm Matrix.ext_iff` |
| `Matrix.IsHermitian.cfc_id` | `cfc_id' ℝ A h` |
| `Matrix.IsHermitian.cfc_one` | `cfc_const_one ℝ A h` |
| `Matrix.IsHermitian.commute_cfc` | `Commute.cfc_real h f` |
| `Matrix.IsHermitian.real_smul` | `Matrix.IsHermitian.smul h rfl` |
| `PermGroups.mem_smul_iff` | `mem_leftCoset_iff b` |
| `Summable.of_abs_le` | `Summable.of_norm_bounded h h_1` |
| `YoungDiagram.card_le_card` | `Finset.card_le_card h` |
| `YoungDiagram.le_def` | `IsConcreteLE.le_iff` |

**Cases of one Mathlib theorem.** `exact?` missed these seven. The last two were in paclib until 2026-12-29, the others until 2026-12-27.

| Lemma | Proof |
|---|---|
| `Finsupp.sum_id` | `Finsupp.sum_fintype` |
| `IsStarProjection.mul_self` | `IsStarProjection.isIdempotentElem` |
| `Matrix.isHermitian_cfc` | `IsSelfAdjoint.cfc` |
| `YoungDiagram.ext_mem` | `SetLike.ext h` |
| `YoungDiagram.mem_of_le` | `μ.isLowerSet h hc` |
| `Dioph.diophFn_const` | `Dioph.const_dioph` |
| `Real.logb_two_le_logb_two` (`Real.logb_two_mono` in paclib) | `Real.logb_le_logb_of_le one_lt_two` |

The output of `scripts/exact/check.py` is [crypto-notes.json](../scripts/exact/crypto-notes.json): 126 statements, of which 18 timed out and count as not proved.
The other eight do not survive printing and were checked by hand, and so were two of the 126 whose printed form does not
elaborate (`FiniteField.exists_extension` and `Matrix.sum_eigenvalues_mul_conjTranspose_comm`). `exact?` proves one of these ten,
`mem_smul_iff`. As before, the rule is a floor: many of the lemmas that stay are one step from Mathlib.

**Left for later**, because each rests on a longer development: `Equiv.Perm.exists_monoidHom_of_coxeter` (the Coxeter presentation of the
symmetric group) and `MvPolynomial.footprint_bound`.

## 3. Definitions that are cases of one

`Skeletons.lean` replaces the constants of a definition by variables and groups the definitions that become equal. On `shared` it compared 2,221
of the 2,533 definitions and types it read (the other 312 use pattern matching or recursion) and found 100 groups. Small groups are mostly
accidents, such as two definitions that both apply a function to a pair. Reading them left the 18 families below. On
2026-12-27 each was checked against the rules of SPEC §9.4: a general definition has to cover two or more definitions, and at least one useful lemma
has to be provable once for all of them.

**Now in paclib.** Four general definitions, which cover 24 of the library's definitions and four of Mathlib's.

| General definition | Covers | Proved once |
|---|---|---|
| `IsDerivationOf R l a`: `l` is a derivation that contains `a` (`Paclib/Logic/Derivation/Refutation.lean`) | the refutations of resolution, parity resolution, cutting planes (two versions), Lovász–Schrijver (two versions), polynomial calculus and Frege systems, and Frege proofs | soundness, more rules, translation, simulation of one system by another |
| `ReducibleBy C p q`: a function of the kind `C` reduces `p` to `q` (`Paclib/Computability/Reduce.lean`) | `KarpReduces`, `ManyOneReduces`; `PolyDecidable`, `IsDecidable`, `PDec`, `CDec`, `SpaceDec`; Mathlib's `ManyOneReducible`, `OneOneReducible`, `ComputablePred`, `PrimrecPred` | composition, complements, more functions |
| `HasCostLE cost Computes f s`: some object of cost at most `s` computes `f` (`Paclib/Computability/Cost.lean`) | `HasDecisionTree`, `MapInSize`, `InWires`, `IsProductOf` | larger costs, simulation, a least cost exists |
| `ExpandsOn T size count r c`: every small `S ∈ T` has a count of at least `c * size S` (`Paclib/Combinatorics/Expansion.lean`) | `Bipartite.IsExpander`, `IsBoundaryExpander`; `CNF.Expands`, `BoundaryExpands` | smaller sets and factors, counting more |

Decidable problems and reductions were two families. They are one definition, because to decide `p` is to reduce it to `fun b => b = true`.

`exact?` proves none of the lemmas from Mathlib and a copy of the definitions. The links are in two files:

* `CaseStudies/CryptoNotes/Families.lean` is part of the build. It has ten of the 24, with copies of the originals in
  `OriginalFamilies.lean`, and applies the shared lemmas: soundness of parity resolution, and "a boundary expander is an expander" for both kinds.
* `scripts/corpora/CryptoLinks.lean` has all 24, for the library itself.

**What the tool did and what was done by hand.** `generalize_decl` wrote a common form for the refutations (after a fix, see
[generalize.md](generalize.md)), for the two reductions, for decision trees with products of gates, and for each pair of
expanders. It found a shared lemma by itself for the reductions (`KarpReduces.compl`) and for the CNF expanders
(`CNF.Expands.mono`). The other shared lemmas, the step from reductions to decidable problems, and the one definition for both pairs
of expanders are by hand.

**Not in paclib.**

| Definitions | Why not |
|---|---|
| `P`, `PSPACE`, `PPoly`; `E`, `NE`; `EXP`, `NEXP` | the common form is a union, `⋃ c, F (g c)`, which Mathlib can already write |
| `BPP`, `RP`, `MA`, `AM` | the common form is a preimage |
| `PromiseProblem.NPHard`, `RandomlyNPHard` | the common form is "for all `L ∈ NP`"; no lemma that says more than the definition |
| `Cryptography.Efficient`, `PPT`, `Shared.Quantum.QPT` | the common form only packs arguments into a pair |
| `KLAtMost`, `ChiSqAtMost` | follows the rules (the tool finds `KLAtMost.mono`), but rests on the library's own type of distributions, `Law` |
| `EncryptionExists`, `CCAEncryptionExists`; `DecisionLPN`, `SearchLPN`; the pairs of `IsEfficient` | rest on the library's own cryptography, and no shared lemma |
| `SimpleGraph.IsMatching`, `IsPerfectMatching` | the common form is an image of a set |
| `HasClique`, `HasIndependent` | no shared lemma |
| `PAdd`, `PMul` | the `to_additive` pattern; no shared lemma |
| `ParityResolution.Infers`, `CuttingPlanes.SemanticInfers` | inductive types, which the tool does not handle |

**The whole library.** `paclib common` on all 992 files compares 2,222 definitions in 33 seconds and tries 41 groups. For 38 it finds no
shared lemma. The three that it keeps are the CNF expanders; `traceLeft` and `traceRight`, the two partial traces of a
matrix; and `Oblivious.listCell` with `Composition.buffer`, which both read a list at an integer position. The last two are not in paclib. The partial
traces are the better candidate.

Neither search finds §1, where the definitions are written differently and the link needs a proof.

## 4. How to run it again

The scripts are in `scripts/corpora`, and each says at the top how to use it.

* `Links.lean`: what each declaration mentions and which modules use it.
* `shared.py`: the lemmas about Mathlib that several modules share, written for `scripts/exact/check.py`.
* `Skeletons.lean`: the groups of §3.
* `Home.lean`: the Mathlib module at which a lemma belongs.
* `CryptoLinks.lean`: the links of §3 to the library itself. It needs a build of `shared`, and paclib's five files compiled for the library's version of Lean.

## 5. What is next in this library

* The other 1,349 theorems that mention only Mathlib, starting with the 256 that one other file uses.
* The basic lemmas about the library's own definitions, once those definitions have a place in paclib. SPEC §9.1 leaves that question open.
* The partial traces of §3.
