# The crypto-notes library: first batch

The first repository of [corpora.md](corpora.md) §1 is the shared library in note 000017 of
[anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) (commit `a9d52cd`, MIT or CC0). This page says what
paclib took from it, how it was chosen, and what is left. It covers definitions and basic lemmas. The library's main results are not touched.

| | |
|---|---|
| Built | `shared`: 992 of 992 files, no errors, about 15 minutes on the test machine. `common`: 234 of 234 |
| Not built | `block-ciphers`, which also needs note 000018 |
| Read by the scripts | `shared`: 16,087 declarations, of which 13,379 theorems and 2,708 definitions and types |
| In paclib now | one definition with its links, and 127 lemmas in 57 modules |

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
| `Paclib.StraightLine`, which covers the circuits of the two VP ≠ VNP proofs | `straightLine_iff_isDerivation` | `Paclib/Computability/Circuit/Derivation.lean` |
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
| Left for later | 2 |
| **In paclib** | **121** |

Six more came with them because a proof uses them, which makes 127: `YoungDiagram.succ_mul_succ_le_card`,
`Matrix.IsHermitian.cfc_mul_eq_mul_cfc` and `Matrix.IsHermitian.cfc_mul_self` from the library, and three new ones,
`Matrix.continuousOn_spectrum`, `Matrix.IsHermitian.exists_polynomial_cfc` and `Matrix.conjTranspose_mul_self_eq_one_iff_orthonormal`.
`exact?` proves none of the six.

**Where they are.** Each lemma is at the path of the last Mathlib module that its statement or its proof needs. `Home.lean` finds the
module; for a few lemmas we chose between two modules neither of which imports the other. Each docstring gives the original name.

**Proofs.** The library is on Lean 4.34.1, so everything was ported to 4.36.0. Where a shorter proof from Mathlib was found it
replaces the original. The search was by hand plus a run of nine standard tactics on every statement, so "shortest" means the shortest found.
On 2026-12-27 the proofs were put into H-form (SPEC §9.1), which made some of them longer.
All 127 use only Lean's three standard axioms.

**Statements that changed.**

* `Matrix.cfc_sub`, `cfc_mul` and `cfc_const_mul` no longer assume that the matrix is Hermitian.
* `MeasureTheory.integral_comp_affine` no longer assumes that the function is measurable or that `a ≠ 0`.
* Types in `Type` are now in `Type*`, except in `Dioph.diophFn_const`.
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

The output of `scripts/exact/check.py` is [crypto-notes.json](../scripts/exact/crypto-notes.json): 126 statements, of which 18 timed out and count as not proved.
The other eight do not survive printing and were checked by hand, and so were two of the 126 whose printed form does not
elaborate (`FiniteField.exists_extension` and `Matrix.sum_eigenvalues_mul_conjTranspose_comm`). `exact?` proves one of these ten,
`mem_smul_iff`. As before, the rule is a floor: many of the lemmas that stay are one step from Mathlib.

**Left for later**, because each rests on a longer development: `Equiv.Perm.exists_monoidHom_of_coxeter` (the Coxeter presentation of the
symmetric group) and `MvPolynomial.footprint_bound`.

## 3. Definitions that look like cases of one

`Skeletons.lean` replaces the constants of a definition by variables and groups the definitions that become equal. On `shared` it compared 2,221
of the 2,533 definitions and types it read (the other 312 use pattern matching or recursion) and found 100 groups. Small groups are mostly
accidents, such as two definitions that both apply a function to a pair. Reading them leaves these families, which are material for the
generalization tool. None of them has been generalized here.

| Definitions | What differs |
|---|---|
| `Refutation` of resolution, parity resolution, cutting planes (two versions) and Lovász–Schrijver (two versions) | the inference rule and the contradiction |
| `Complexity.P`, `PSPACE`, `PPoly` | `DTIME`, `DSPACE`, `SIZE` |
| `E`, `NE`; `EXP`, `NEXP` | `DTIME`, `NTIME`. With the growth rate as a variable too, these four and the three above are one definition |
| `BPP`, `RP`, `MA`, `AM` | the class of promise problems |
| `PolyDecidable`, `IsDecidable`; `PDec`, `CDec`, `SpaceDec` | which functions count as computable |
| `KarpReduces`, `ManyOneReduces` | the same |
| `PromiseProblem.NPHard`, `RandomlyNPHard` | the kind of reduction |
| `Shared.Quantum.IsProductOf`, `Complexity.HasDecisionTree` | the kind of object, its size and its value: "some object of size at most `s` computes `f`" |
| `Cryptography.Efficient`, `PPT`, `Shared.Quantum.QPT` | `PolyTime`, `Samplable`, `QSamplable` |
| `EncryptionExists`, `CCAEncryptionExists` | the notions of correctness and security |
| `DecisionLPN`, `SearchLPN` | the hardness notion |
| `IsEfficient` of `Obfuscator` and `ProgramObfuscator`, and of `Puncturable` and `MultiPuncturable` | the operations |
| `Bipartite.IsExpander`, `IsBoundaryExpander`; `CNF.Expands`, `BoundaryExpands` | neighbors or unique neighbors |
| `SimpleGraph.IsMatching`, `IsPerfectMatching` | the property of the subgraph |
| `HasClique`, `HasIndependent` | `true`, `false` |
| `KLAtMost`, `ChiSqAtMost` | the divergence |
| `ParityResolution.Infers`, `CuttingPlanes.SemanticInfers` | the kind of line and when it holds |
| `Complexity.PAdd`, `PMul` | `0` and `+`, `1` and `*`: the `to_additive` pattern |

The search sees only definitions that are equal once constants are variables. It does not find §1, where the definitions are
written differently and the link needs a proof.

## 4. How to run it again

The scripts are in `scripts/corpora`, and each says at the top how to use it.

* `Links.lean`: what each declaration mentions and which modules use it.
* `shared.py`: the lemmas about Mathlib that several modules share, written for `scripts/exact/check.py`.
* `Skeletons.lean`: the groups of §3.
* `Home.lean`: the Mathlib module at which a lemma belongs.

## 5. What is next in this library

* The other 1,349 theorems that mention only Mathlib, starting with the 256 that one other file uses.
* The basic lemmas about the library's own definitions, once those definitions have a place in paclib. SPEC §9.1 leaves that question open.
* The families of §3.
