# Bundles: hypotheses that go together

[SPEC §9.2](../SPEC.md#92-constructions) calls a set of variables and hypotheses that several statements share a *bundle*, and wants it to become a `structure`.
This page is about the first step (2026-12-28): a search that lists the bundles that come up most.

Two other tools began here and have pages of their own. [`#family`](families.md) sees when a bundle for two, three or four objects is a case of a family of any size. For the largest family, systems of rings,
[a tool](ring-systems.md) states theorems about three rings for any number of them.

## 1. What it should do

List the sets of hypotheses that come up most in the theorems of a library and in the steps of their proofs, so that a person can see which of them are mathematical objects that deserve a name.

- **It writes no structures.** Choosing the fields has been a mathematical decision each time so far (§8). A tool that proposes structures is planned ([SPEC §8](../SPEC.md#8-the-plan)).
- **Bundles are worth keeping.** The question was whether they look like real mathematical objects. The project owner's answer is yes, and keep them (2026-12-28), with the remark that the real
  test is whether mathematicians see them that way too.

## 2. Using it

```sh
lake build Lemmas paclib
lake env lean --run scripts/gen/Twins.lean /tmp/twins.txt
python3 scripts/bundles/run.py read --steps --twins /tmp/twins.txt --out /tmp/paclib.jsonl Paclib
python3 scripts/bundles/run.py list /tmp/paclib.jsonl

python3 scripts/bundles/run.py read --steps --twins /tmp/twins.txt --out /tmp/mathlib.jsonl Mathlib
python3 scripts/bundles/run.py list --min 8 /tmp/mathlib.jsonl
python3 scripts/bundles/run.py list --min 8 --files 5 /tmp/mathlib.jsonl   # only what is in five files or more
```

`list` takes several files at once and counts them together. `read` also takes a part of a library, such as `Mathlib.Topology`. For another project, build
it and give its folder: `read --package .lake/corpora/tauceti … TauCeti` (here at the tag `v4.36.0`, commit `d91980b`). `--classes` lists class assumptions that go together, such as
`[Field α] [LinearOrder α] [IsStrictOrderedRing α]`.

## 3. How it works

`lake exe paclib bundles` (`Paclib/Tactic/Bundles.lean`) reads the hypotheses of every theorem from a build, and those of every `have` step from the proof terms.
Nothing is elaborated again: all of Mathlib takes about two minutes. `scripts/bundles/mine.py` finds the bundles, and `scripts/bundles/run.py` runs both and prints the list.

- **The same hypothesis** means the same up to renaming variables. Instances and universes do not count, so `0 < a` in a field and in an ordered ring
  agree. `a > b` is `b < a`, `P ∧ Q` is two hypotheses, and the sides of `≠`, `=`, `Disjoint` and the like may be swapped. No constant becomes a variable.
- **A bundle is connected.** Its hypotheses are tied together by variables that stand for terms. Sharing only a type is not enough, so `0 < a` and `0 < b`
  alone are not a bundle.
- **A bundle is as large as it can be** without losing a theorem.
- **A step** has the hypotheses that its statement and its proof use. If it uses an earlier step, it also has what that one needed. This is where H-form
  helps: a step that states its hypotheses is easy to compare. Proofs that are not in H-form have steps too, and these are read in the same way.
- **Has a name** means that a structure, or a definition that is a conjunction, says exactly this ("in" means that it says more).
- **Variants.** Two bundles with half of their hypotheses and half of their theorems in common are listed once.

## 4. How it is tested

`python3 scripts/bundles/test.py` checks the search on small examples, and CI runs it.

Whether the bundles are real objects was judged once, by reading the top of the lists (§6). These readings are one judgment by Claude, made after seeing the results, with
no bar set beforehand. They are there to be disagreed with.

## 5. What it can't do yet

Hypotheses that say the same in different words are not matched (`n ≠ 0` and `0 < n`). The additive twins made by `to_additive` are left
out, but order duals made by `to_dual` are not. For pairs that are part of a larger bundle, both are listed. `Has a name` can miss a definition that is written another way.

**It does not notice a structure for a part of a bundle.** It looks for one that has the whole set of hypotheses, so it did not find that Mathlib's `GroupExtension` has a quarter of a set of twelve, twice
([existing-tools.md](existing-tools.md) §8).

## 6. What came up (2026-12-28)

**In short.** By Claude's reading, half of them look like real mathematical objects when there are at least three hypotheses: 10 of the top 20 in Mathlib. Pairs are mostly two
facts that happen to meet, such as `a ∈ s` and `b ∈ s`. paclib itself has almost no bundles yet.

| | Theorems | Steps | Bundles in at least | Three or more hypotheses | Two hypotheses |
|---|---|---|---|---|---|
| paclib | 1,076 | 1,359 | 3 theorems | 1 | 10 |
| Tau Ceti, the basic folders | 5,867 | 4,379 | 3 theorems | 28 | 95 |
| Mathlib, all of it | 244,631 | 46,363 | 8 theorems | 264 | 841 |

Variants of one bundle count once here. Tau Ceti is `Order`, `Logic`, `SetTheory`, `Data`, `Computability`, `Algebra/Order` and
`Algebra/Group` with everything they import: 709 of about 34,000 files.

*Theorems* counts the theorems that have the bundle in their statement or in a step of their proof, and *Steps* counts the steps. The tables are sorted by the
number of hypotheses that the theorems would lose if one structure stood for the bundle. "(classes)" means that every hypothesis is a
class assumption in square brackets, so the bundle would be a `class` and not a `structure`.

### Mathlib, three or more hypotheses

| | Theorems | Files | Steps | Variables and hypotheses | Reading |
|---|---|---|---|---|---|
| 1 | 68 | 1 | 2 | `(Wₗ Wᵣ : MorphismProperty C)`<br>`Wₗ.ContainsIdentities`, `Wᵣ.ContainsIdentities`, `Wₗ.HasPullbacksAgainst Wᵣ`, `Wₗ.IsStableUnderBaseChangeAgainst Wᵣ`, `Wᵣ.IsStableUnderBaseChangeAgainst Wₗ`, `Wₗ.IsStableUnderComposition`, `Wᵣ.IsStableUnderComposition` (classes) | **Yes.** Two classes of maps that spans can be built from |
| 2 | 41 | 1 | 2 | `(c : ℤ → ComplexShape κ)` `(r₀ r r' n₁ : ℤ)` `(data : SpectralSequenceDataCore ι c r₀)` `(pq' : κ)` `(i₀ i₁ i₂ i₃ : ι)`<br>`r + 1 = r'`, `r₀ ≤ r`, `i₀ = data.i₀ r pq' ⋯`, `i₁ = data.i₁ pq'`, `i₂ = data.i₂ pq'`, `i₃ = data.i₃ r pq' ⋯`, `n₁ = data.deg pq'` | **Yes.** A place on a page of a spectral sequence, with its indices. 14 hypotheses in the longest version |
| 3 | 32 | 10 | 0 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)` `(σ₂₃ : R₂ →+* R₃)` `(σ₃₂ : R₃ →+* R₂)` `(σ₁₃ : R₁ →+* R₃)` `(σ₃₁ : R₃ →+* R₁)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂`, `RingHomInvPair σ₂₃ σ₃₂`, `RingHomInvPair σ₃₂ σ₂₃`, `RingHomInvPair σ₁₃ σ₃₁`, `RingHomInvPair σ₃₁ σ₁₃`, `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃`, `RingHomCompTriple σ₃₂ σ₂₁ σ₃₁` (classes) | No. Three rings with maps both ways, spelled out for type inference. **Yes** as a family of rings ([families.md](families.md)) |
| 4 | 29 | 1 | 0 | `(F : C₁ ⥤ C₂₃ ⥤ C₄)` `(G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃)` `(c₁ : ComplexShape ι₁)` `(c₂ : ComplexShape ι₂)` `(c₃ : ComplexShape ι₃)` `(K₁ : HomologicalComplex C₁ c₁)` `(K₂ : HomologicalComplex C₂ c₂)` `(K₃ : HomologicalComplex C₃ c₃)` `(c₁₂ : ComplexShape ι₁₂)` `(c₂₃ : ComplexShape ι₂₃)` `(c₄ : ComplexShape ι₄)`<br>`G₂₃.PreservesZeroMorphisms`, `∀ (X : C₂), (G₂₃.obj X).PreservesZeroMorphisms`, `F.PreservesZeroMorphisms`, `∀ (X₁ : C₁), (F.obj X₁).Additive`, `K₂.HasMapBifunctor K₃ G₂₃ c₂₃`, `c₁.Associative c₂ c₃ c₁₂ c₂₃ c₄`, `K₁.HasMapBifunctor (K₂.mapBifunctor K₃ G₂₃ c₂₃) F c₄` (classes) | No. Conditions for a total complex to exist |
| 5 | 81 | 3 | 0 | `(c₁ : ComplexShape I₁)` `(c₂ : ComplexShape I₂)` `(K₁ : HomologicalComplex C₁ c₁)` `(K₂ : HomologicalComplex C₂ c₂)` `(F : C₁ ⥤ C₂ ⥤ D)` `(c : ComplexShape J)`<br>`F.PreservesZeroMorphisms`, `∀ (X : C₁), (F.obj X).PreservesZeroMorphisms`, `K₁.HasMapBifunctor K₂ F c` (classes) | No. The same, for two complexes |
| 6 | 69 | 23 | 51 | `(P : Ideal B)` `(p : Ideal A)`<br>`p.IsPrime`, `P.IsPrime`, `P.LiesOver p` (classes) | **Yes.** A prime ideal over a prime ideal |
| 7 | 63 | 5 | 3 | `(F : C ⥤ D)`<br>`F.Additive`, `PreservesFiniteLimits F`, `PreservesFiniteColimits F` (classes) | **Yes.** An exact additive functor |
| 8 | 18 | 5 | 0 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)` `(σ₂₃ : R₂ →+* R₃)` `(σ₁₃ : R₁ →+* R₃)` `(σ₃₄ : R₃ →+* R₄)` `(σ₄₃ : R₄ →+* R₃)` `(σ₂₄ : R₂ →+* R₄)` `(σ₁₄ : R₁ →+* R₄)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂`, `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃`, `RingHomInvPair σ₃₄ σ₄₃`, `RingHomInvPair σ₄₃ σ₃₄`, `RingHomCompTriple σ₂₁ σ₁₄ σ₂₄`, `RingHomCompTriple σ₂₄ σ₄₃ σ₂₃`, `RingHomCompTriple σ₁₃ σ₃₄ σ₁₄` (classes) | No. As 3. **Yes** as the same family ([families.md](families.md)) |
| 9 | 59 | 10 | 51 | `(i₁ i₂ i₃ : Fin 3)`<br>`i₁ ≠ i₂`, `i₁ ≠ i₃`, `i₂ ≠ i₃` | **Yes.** The corners of a triangle in some order: a permutation of `Fin 3` |
| 10 | 50 | 5 | 2 | `(S₁ S₂ : ShortComplex C)` `(φ : S₁ ⟶ S₂)`<br>`Epi φ.τ₁`, `IsIso φ.τ₂`, `Mono φ.τ₃` (classes) | **Yes.** A map of short complexes that preserves homology |
| 11 | 50 | 2 | 2 | `(S : Set ℝ)` `(x y : ℝ)`<br>`x ∈ S`, `y ∈ S`, `x < y` | No. Two points of a set, in order |
| 12 | 23 | 2 | 1 | `(c : ComplexShape ι)` `(c' : ComplexShape ι')` `(e : c.Embedding c')` `(i j k : ι)` `(i' j' k' : ι')`<br>`e.f j = j'`, `c.prev j = i`, `c'.prev j' = i'`, `c.next j = k`, `c'.next j' = k'` | **Yes.** A place in a complex, with its neighbours, and its image in a longer complex |
| 13 | 29 | 2 | 3 | `(W : Projective F)` `(P Q : Fin 3 → F)`<br>`W.Equation P`, `W.Equation Q`, `P 2 ≠ 0`, `Q 2 ≠ 0` | **Yes.** Two affine points of an elliptic curve in projective coordinates |
| 14 | 43 | 14 | 8 | `(s t : R)`<br>`0 ≤ s`, `0 ≤ t`, `s + t = 1` | **Yes.** The weights of a convex combination of two points |
| 15 | 40 | 7 | 0 | `(σ₁₂ : 𝕜 →+* 𝕜₂)` `(σ₂₁ : 𝕜₂ →+* 𝕜)`<br>`RingHomIsometric σ₁₂`, `RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂` (classes) | No. As 3 |
| 16 | 40 | 2 | 0 | `(p : ℕ)`<br>`ExpChar M p`, `ExpChar K p`, `PerfectRing M p` (classes) | No. Conditions on fields of characteristic `p` |
| 17 | 24 | 7 | 0 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)` `(σ₃₂ : R₃ →+* R₂)` `(σ₃₁ : R₃ →+* R₁)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂`, `RingHomCompTriple σ₃₂ σ₂₁ σ₃₁`, `RingHomCompTriple σ₃₁ σ₁₂ σ₃₂` (classes) | No. As 3. **Yes** as the same family ([families.md](families.md)) |
| 18 | 8 | 1 | 2 | `(F₁ F₂ : IntermediateField K L)`<br>`IsTorsionFree R₁ ↥F₁`, `IsScalarTower A (↥F₂) L`, `IsScalarTower A R₂ ↥F₂`, `IsScalarTower R₁ (↥F₁) L`, `IsScalarTower R₂ (↥F₂) L`, `IsSeparable K ↥F₂`, `IsSeparable (↥F₁) L`, `IsFractionRing R₁ ↥F₁`, `IsFractionRing R₂ ↥F₂`, `F₁.LinearDisjoint ↥F₂` | No. The setting of one theorem |
| 19 | 35 | 8 | 15 | `(μ ν : Measure α)`<br>`IsFiniteMeasure μ`, `IsFiniteMeasure ν`, `μ ≪ ν` | **Yes.** Two finite measures with a density |
| 20 | 14 | 1 | 0 | `(X Y U V : Scheme)` `(f : X ⟶ Y)` `(iU : U ⟶ X)` `(iV : V ⟶ X)`<br>`QuasiCompact f`, `QuasiSeparated f`, `QuasiCompact iU`, `QuasiSeparated iU`, `QuasiCompact iV`, `QuasiSeparated iV` (classes) | No. The object is one map that is quasi-compact and quasi-separated, here three times |

Further down, with fewer theorems, there are more objects: the octahedron of three distinguished triangles (18 theorems), a periodic
holomorphic function on the upper half-plane that is bounded at `i∞` (23), and the two-sided setting of Sion's minimax theorem, with seven hypotheses (9).

### Tau Ceti, three or more hypotheses

| | Theorems | Files | Steps | Variables and hypotheses | Reading |
|---|---|---|---|---|---|
| 1 | 15 | 3 | 38 | `(P K : Matrix ι κ ℝ)` `(u a : ι → ℝ)` `(v b : κ → ℝ)`<br>`P.IsDiagonalScaling K u v`, `P.HasMarginals a b`, `∀ (i : ι) (j : κ), 0 < K i j`, `∀ (i : ι), 0 < a i`, `∀ (i : κ), 0 < v i` | **Yes.** A Sinkhorn scaling: the plan `P = diag(u) K diag(v)` with marginals `a` and `b` |
| 2 | 14 | 1 | 13 | `(a : ι → ℝ)` `(b : κ → ℝ)` `(P : Matrix ι κ ℝ)`<br>`∀ (i : ι), 0 < a i`, `∀ (i : κ), 0 < b i`, `P ∈ transportPolytope a b` | **Yes.** A transport plan between two positive vectors |
| 3 | 13 | 4 | 7 | `(B : ℕ → Finset ℕ)`<br>`Monotone B`, `Computable fun s => equivBitIndices.symm (B s)`, `¬ComputablePred fun x => x ∈ stageLimit B` | **Yes.** A set enumerated in finite stages that is not computable |
| 4 | 9 | 3 | 10 | `(P K : Matrix ι κ ℝ)` `(u : ι → ℝ)` `(v : κ → ℝ)`<br>`P.IsDiagonalScaling K u v`, `∀ (i : ι), 0 < u i`, `∀ (i : κ), 0 < v i` | The object of 1, with other hypotheses |
| 5 | 8 | 1 | 3 | `(a f : ι → ℝ)` `(b g : κ → ℝ)` `(ε : ℝ)` `(C P : Matrix ι κ ℝ)`<br>`0 < ε`, `P ∈ transportPolytope a b`, `∀ (i : ι) (j : κ), P i j = a i * b j * exp ((f i + g j - C i j) / ε)` | The object of 2, for the optimal plan |
| 6 | 4 | 2 | 1 | `(a : ι → ℝ)` `(b : κ → ℝ)` `(P : Matrix ι κ ℝ)`<br>`∀ (i : ι), 0 < a i`, `∀ (i : κ), 0 < b i`, `∀ (i : ι) (j : κ), 0 ≤ P i j`, `P.HasMarginals a b` | The object of 2 |
| 7 | 4 | 1 | 1 | `(r M : ℕ)` `(w : Fin r → G)` `(x : Fin r → ℤ)`<br>`∀ (i : Fin r), 0 ≤ w i`, `∑ i, x i • w i = 0`, `0 < M`, `∀ (i : Fin r), (x i).natAbs ≤ M` | No. The state in the middle of one proof |
| 8 | 3 | 1 | 0 | `(n : ℕ)` `(p : 𝕜)` `(f : H →+ AddCircle p)` `(u : H)`<br>`NeZero p`, `0 < n`, `Injective ⇑f`, `range ⇑f = ↑(torsionBy (AddCircle p) ↑n)`, `f u = ↑(p / ↑n)` | Perhaps. A cyclic group with a chosen generator |
| 9 | 3 | 1 | 4 | `(α β α' β' l : ℝ)`<br>`0 ≤ α`, `0 ≤ β`, `0 ≤ β'`, `1 ≤ l`, `α * β' ≤ l ^ 2 * (β * α')` | No. Numbers in one inequality |
| 10 | 5 | 2 | 2 | `(A₀ A₁ : Set ℕ)`<br>`Disjoint A₀ A₁`, `REPred fun x => x ∈ A₀`, `REPred fun x => x ∈ A₁` | **Yes.** Two disjoint sets that can be enumerated |
| 11 | 3 | 1 | 3 | `(R K : Matrix ι κ ℝ)` `(u : ι → ℝ)` `(v : κ → ℝ)`<br>`R.IsDiagonalScaling K u v`, `∀ (i : ι) (j : κ), K i j ≠ 0`, `∀ (i : ι), u i ≠ 0`, `∀ (i : κ), v i ≠ 0` | The object of 1 |
| 12 | 3 | 2 | 4 | `(p a m' n' m : ℕ)`<br>`Prime p`, `¬p ∣ m'`, `¬p ∣ n'`, `m = p ^ a * m'` | No. Two numbers with the power of `p` taken out |

Six of the twelve are about two objects, the scaling and the plan.

### paclib

The only bundle of three is a prime `p` with two numbers below it (3 theorems, in one file). The most common pairs are `r < p` with `a < p` (6 theorems), and
`p ∣ n` with `n ≠ 0` (4). This is no surprise: paclib's lemmas come from many places and were chosen to have few hypotheses.
The run on the larger library of 2026-12-29 is in [existing-tools.md](existing-tools.md). It found no structure either, and `#family` led to two lemmas.

On 2026-12-30, with the lemmas on Herbrand quotients, the first large bundle came up: two short exact sequences of groups with homomorphisms between them in both directions, twelve hypotheses in five theorems. Mathlib has a structure for
one short exact sequence, `GroupExtension`, and the theorems use it now ([existing-tools.md](existing-tools.md) §8).

### Mathlib, two hypotheses

| | Theorems | Files | Steps | Variables and hypotheses | Has a name |
|---|---|---|---|---|---|
| 1 | 453 | 40 | 6 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂` (classes) |  |
| 2 | 311 | 105 | 102 | `(s : Set α)` `(a b : α)`<br>`a ∈ s`, `b ∈ s` | in `CategoryTheory.SimplicialThickening.Path` |
| 3 | 278 | 69 | 37 | `(ι : C ⥤ A)`<br>`ι.Full`, `ι.Faithful` (classes) | in `CategoryTheory.Coreflective` |
| 4 | 196 | 27 | 24 | `(p : ℕ)`<br>`Fact (Prime p)`, `CharP k p` (classes) |  |
| 5 | 170 | 42 | 45 | `(a : ℝ≥0∞)`<br>`a ≠ 0`, `a ≠ ∞` |  |
| 6 | 143 | 35 | 85 | `(P : Ideal A)` `(Q : Ideal B)`<br>`Q.LiesOver P`, `Q.IsPrime` (classes) |  |
| 7 | 140 | 31 | 31 | `(μ : Measure α)` `(s : Set α)`<br>`MeasurableSet s`, `μ s ≠ ∞` |  |
| 8 | 132 | 38 | 49 | `(a b c : α)`<br>`a ≠ b`, `a ≠ c` | in `Sbtw` |
| 9 | 114 | 42 | 10 | `(j k l : J)`<br>`k ≤ l`, `l ≤ j` |  |
| 10 | 111 | 5 | 140 | `(H : LieSubalgebra K L)`<br>`H.IsCartanSubalgebra`, `IsTriangularizable K (↥H) L` (classes) |  |
| 11 | 105 | 6 | 1 | `(W : MorphismProperty C)`<br>`W.IsMultiplicative`, `W.RespectsIso` (classes) |  |
| 12 | 105 | 61 | 75 | `(x : X)` `(K : Set X)`<br>`IsOpen K`, `x ∈ K` | `TopologicalSpace.OpenNhdsOf` |
| 13 | 96 | 4 | 5 | `(p : ℕ)`<br>`ExpChar R p`, `PerfectRing R p` (classes) |  |
| 14 | 95 | 3 | 0 | `(F : C₁ ⥤ C₂ ⥤ D)`<br>`F.PreservesZeroMorphisms`, `∀ (X : C₁), (F.obj X).PreservesZeroMorphisms` (classes) |  |
| 15 | 85 | 20 | 100 | `(κ : Cardinal.{w})`<br>`Fact κ.IsRegular`, `IsCardinalFiltered A κ` (classes) |  |

Three pairs that are not classes are objects by our reading, and Mathlib has no structure for them that the search could find: a positive finite number in
`ℝ≥0∞` (170 theorems), a measurable set of finite measure (140), and an exponent in `(0, 1]` (75). For an open set around a point (105) it has one,
`TopologicalSpace.OpenNhdsOf`, and the theorems still list both hypotheses.

## 7. What this suggests

- **Start from three hypotheses.** A structure for a pair saves one hypothesis and costs a new name.
- **The number of files tells two kinds apart.** A bundle in one file is usually the author's `variable` block, so the author already
  treats it as an object. A bundle in many files is an idea that nobody has named.
- **Often recurring is not enough.** The ring homomorphism classes (rows 3, 8, 15 and 17) recur the most, and Mathlib writes them out on purpose so that
  type inference can find them. The project owner saw what they have in common: one family of rings with homomorphisms between them. It is a structure now
  ([ring-systems.md](ring-systems.md)). Theorems can be stated with it in place of Mathlib's classes.
- **The best places to look are other people's projects**, not paclib. The clearest candidates are the Sinkhorn scaling and the enumeration in stages, both in Tau Ceti.

## 8. Two structures, written by hand

The first and the third bundle of Tau Ceti are now structures, in `scripts/bundles/tauceti/`. The theorems that have the bundle are stated again with the
structure. The files import Tau Ceti, so they are not part of paclib's library or of CI. They were checked by hand against commit `d91980b`:

```sh
cd .lake/corpora/tauceti
lake build TauCeti.Data.Matrix.Sinkhorn.Rate TauCeti.Computability.SacksSplitting.Degree
lake env lean ../../../scripts/bundles/tauceti/SinkhornScaling.lean
lake env lean ../../../scripts/bundles/tauceti/Enumeration.lean
```

### The Sinkhorn scaling

```lean
structure IsSinkhornScaling (P K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) : Prop where
  scaling : IsDiagonalScaling P K u v      -- P i j = u i * K i j * v j
  marginals : HasMarginals P a b           -- row sums a, column sums b
  kernel_pos : ∀ i j, 0 < K i j
  left_pos : ∀ i, 0 < u i
  right_pos : ∀ j, 0 < v j
```

One theorem before and after:

```lean
theorem tendsto_sinkhornPlan_iterate {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} {P : Matrix ι κ ℝ}
    {u : ι → ℝ} {v : κ → ℝ} (hP : IsDiagonalScaling P K u v) (hPm : HasMarginals P a b)
    (hv : ∀ j, 0 < v j) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto (fun n ↦ K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀)) atTop (𝓝 P)

theorem tendsto_sinkhornPlan_iterate (h : IsSinkhornScaling P K u v a b) (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto (fun n ↦ K.sinkhornPlan a b ((K.sinkhornStep a b)^[n] u₀)) atTop (𝓝 P)
```

| 17 theorems | Before | After |
|---|---|---|
| Hypotheses in the statements | 105 | 34 |
| Proofs that show again that `u` is positive | 10 | 0 |
| Characters in the 12 proofs that were redone | 7,265 | 4,272, and 1,415 for the shared facts |

The other five theorems are proved from the originals. For the 12, the originals follow from the new versions with their statements unchanged, and the file shows it.

- **The search did not find the best form.** It found `a` positive, because that is what Tau Ceti assumes. With `u` positive instead, rows and columns
  play the same part, so every fact about rows gives the one about columns. It also includes the hypotheses of
  row 4 of the table, and the positivity of `a` follows.
- **The structure has theorems of its own.** With positive marginals of equal mass there is a Sinkhorn scaling (the Sinkhorn–Knopp theorem), and there is only one
  matrix `P`. One step of the iteration gives another Sinkhorn scaling. All three are short to state now.
- **What it costs.** A few lemmas need only part of the structure. For example, `relEntropyDual_eq_relEntropy` holds without `K` being positive, so it was left as it is.

### The enumeration in finite stages

```lean
structure IsEnumeration (B : ℕ → Finset ℕ) : Prop where
  monotone : Monotone B
  computable : Computable fun s => Finset.equivBitIndices.symm (B s)

structure IsNoncomputableEnumeration (B : ℕ → Finset ℕ) : Prop extends IsEnumeration B where
  not_computable : ¬ComputablePred (· ∈ stageLimit B)
```

- **It is the object that the subject is about.** The sets that have an enumeration are exactly the computably enumerable sets, and the sets that have a noncomputable one
  are exactly those that are not computable. Both are proved in the file.
- **The gain is smaller.** The nine public theorems go from 32 hypotheses to 14. Their proofs stay the same, because they only passed the hypotheses on. The other four of
  the 13 are private to Tau Ceti's files and were not restated.
- **Four theorems nearby do not fit.** The construction of a simple set (`TauCeti.simple_coneAvoidingSet` and three more) asks for stages that are primitive recursive, which is
  more than computable.

### What this shows

A structure pays off when the proofs keep working out the same facts from the hypotheses, as with the scaling. When they only pass the hypotheses on, it saves
reading and little else. And choosing the fields was a mathematical decision both times, so a tool that writes structures should propose them and leave the choice to a person.

### The first structure that paclib uses

Two short exact sequences with homomorphisms between them came up on 2026-12-30, as twelve hypotheses that five theorems shared. The theorems use Mathlib's structure `GroupExtension` for it since ([existing-tools.md](existing-tools.md) §8).
