# Bundles: hypotheses that go together

SPEC §9.2 calls a set of variables and hypotheses that several statements share a *bundle*, and wants it to become a `structure`.
This page is about the first step (2026-12-28): a search that lists the bundles that come up most. It writes no structures. The question was
whether the bundles look like real mathematical objects. The project owner's answer is yes, and keep them (2026-12-28), with the remark that the real
test is whether mathematicians see them that way too. Two structures have been written by hand since (§5), and a tool now sees when a bundle for
two, three or four objects is a case of a family of any size (§6). For the largest family, systems of rings, §7 tests whether theorems about three
rings can be stated for any number of them, and §8 has the tool that writes them.

**In short.** By Claude's reading, half of them do when there are at least three hypotheses: 10 of the top 20 in Mathlib. Pairs are mostly two
facts that happen to meet, such as `a ∈ s` and `b ∈ s`. paclib itself has almost no bundles yet.

| | Theorems | Steps | Bundles in at least | Three or more hypotheses | Two hypotheses |
|---|---|---|---|---|---|
| paclib | 1,076 | 1,359 | 3 theorems | 1 | 10 |
| Tau Ceti, the basic folders | 5,867 | 4,379 | 3 theorems | 28 | 95 |
| Mathlib, all of it | 244,631 | 46,363 | 8 theorems | 264 | 841 |

Variants of one bundle count once here. Tau Ceti is `Order`, `Logic`, `SetTheory`, `Data`, `Computability`, `Algebra/Order` and
`Algebra/Group` with everything they import: 709 of about 34,000 files. The readings are one judgment by Claude, made after seeing the results, with
no bar set beforehand. They are there to be disagreed with.

## 1. What came up

*Theorems* counts the theorems that have the bundle in their statement or in a step of their proof, and *Steps* counts the steps. The tables are sorted by the
number of hypotheses that the theorems would lose if one structure stood for the bundle. "(classes)" means that every hypothesis is a
class assumption in square brackets, so the bundle would be a `class` and not a `structure`.

### Mathlib, three or more hypotheses

| | Theorems | Files | Steps | Variables and hypotheses | Reading |
|---|---|---|---|---|---|
| 1 | 68 | 1 | 2 | `(Wₗ Wᵣ : MorphismProperty C)`<br>`Wₗ.ContainsIdentities`, `Wᵣ.ContainsIdentities`, `Wₗ.HasPullbacksAgainst Wᵣ`, `Wₗ.IsStableUnderBaseChangeAgainst Wᵣ`, `Wᵣ.IsStableUnderBaseChangeAgainst Wₗ`, `Wₗ.IsStableUnderComposition`, `Wᵣ.IsStableUnderComposition` (classes) | **Yes.** Two classes of maps that spans can be built from |
| 2 | 41 | 1 | 2 | `(c : ℤ → ComplexShape κ)` `(r₀ r r' n₁ : ℤ)` `(data : SpectralSequenceDataCore ι c r₀)` `(pq' : κ)` `(i₀ i₁ i₂ i₃ : ι)`<br>`r + 1 = r'`, `r₀ ≤ r`, `i₀ = data.i₀ r pq' ⋯`, `i₁ = data.i₁ pq'`, `i₂ = data.i₂ pq'`, `i₃ = data.i₃ r pq' ⋯`, `n₁ = data.deg pq'` | **Yes.** A place on a page of a spectral sequence, with its indices. 14 hypotheses in the longest version |
| 3 | 32 | 10 | 0 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)` `(σ₂₃ : R₂ →+* R₃)` `(σ₃₂ : R₃ →+* R₂)` `(σ₁₃ : R₁ →+* R₃)` `(σ₃₁ : R₃ →+* R₁)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂`, `RingHomInvPair σ₂₃ σ₃₂`, `RingHomInvPair σ₃₂ σ₂₃`, `RingHomInvPair σ₁₃ σ₃₁`, `RingHomInvPair σ₃₁ σ₁₃`, `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃`, `RingHomCompTriple σ₃₂ σ₂₁ σ₃₁` (classes) | No. Three rings with maps both ways, spelled out for type inference. **Yes** as a family of rings (§6) |
| 4 | 29 | 1 | 0 | `(F : C₁ ⥤ C₂₃ ⥤ C₄)` `(G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃)` `(c₁ : ComplexShape ι₁)` `(c₂ : ComplexShape ι₂)` `(c₃ : ComplexShape ι₃)` `(K₁ : HomologicalComplex C₁ c₁)` `(K₂ : HomologicalComplex C₂ c₂)` `(K₃ : HomologicalComplex C₃ c₃)` `(c₁₂ : ComplexShape ι₁₂)` `(c₂₃ : ComplexShape ι₂₃)` `(c₄ : ComplexShape ι₄)`<br>`G₂₃.PreservesZeroMorphisms`, `∀ (X : C₂), (G₂₃.obj X).PreservesZeroMorphisms`, `F.PreservesZeroMorphisms`, `∀ (X₁ : C₁), (F.obj X₁).Additive`, `K₂.HasMapBifunctor K₃ G₂₃ c₂₃`, `c₁.Associative c₂ c₃ c₁₂ c₂₃ c₄`, `K₁.HasMapBifunctor (K₂.mapBifunctor K₃ G₂₃ c₂₃) F c₄` (classes) | No. Conditions for a total complex to exist |
| 5 | 81 | 3 | 0 | `(c₁ : ComplexShape I₁)` `(c₂ : ComplexShape I₂)` `(K₁ : HomologicalComplex C₁ c₁)` `(K₂ : HomologicalComplex C₂ c₂)` `(F : C₁ ⥤ C₂ ⥤ D)` `(c : ComplexShape J)`<br>`F.PreservesZeroMorphisms`, `∀ (X : C₁), (F.obj X).PreservesZeroMorphisms`, `K₁.HasMapBifunctor K₂ F c` (classes) | No. The same, for two complexes |
| 6 | 69 | 23 | 51 | `(P : Ideal B)` `(p : Ideal A)`<br>`p.IsPrime`, `P.IsPrime`, `P.LiesOver p` (classes) | **Yes.** A prime ideal over a prime ideal |
| 7 | 63 | 5 | 3 | `(F : C ⥤ D)`<br>`F.Additive`, `PreservesFiniteLimits F`, `PreservesFiniteColimits F` (classes) | **Yes.** An exact additive functor |
| 8 | 18 | 5 | 0 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)` `(σ₂₃ : R₂ →+* R₃)` `(σ₁₃ : R₁ →+* R₃)` `(σ₃₄ : R₃ →+* R₄)` `(σ₄₃ : R₄ →+* R₃)` `(σ₂₄ : R₂ →+* R₄)` `(σ₁₄ : R₁ →+* R₄)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂`, `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃`, `RingHomInvPair σ₃₄ σ₄₃`, `RingHomInvPair σ₄₃ σ₃₄`, `RingHomCompTriple σ₂₁ σ₁₄ σ₂₄`, `RingHomCompTriple σ₂₄ σ₄₃ σ₂₃`, `RingHomCompTriple σ₁₃ σ₃₄ σ₁₄` (classes) | No. As 3. **Yes** as the same family (§6) |
| 9 | 59 | 10 | 51 | `(i₁ i₂ i₃ : Fin 3)`<br>`i₁ ≠ i₂`, `i₁ ≠ i₃`, `i₂ ≠ i₃` | **Yes.** The corners of a triangle in some order: a permutation of `Fin 3` |
| 10 | 50 | 5 | 2 | `(S₁ S₂ : ShortComplex C)` `(φ : S₁ ⟶ S₂)`<br>`Epi φ.τ₁`, `IsIso φ.τ₂`, `Mono φ.τ₃` (classes) | **Yes.** A map of short complexes that preserves homology |
| 11 | 50 | 2 | 2 | `(S : Set ℝ)` `(x y : ℝ)`<br>`x ∈ S`, `y ∈ S`, `x < y` | No. Two points of a set, in order |
| 12 | 23 | 2 | 1 | `(c : ComplexShape ι)` `(c' : ComplexShape ι')` `(e : c.Embedding c')` `(i j k : ι)` `(i' j' k' : ι')`<br>`e.f j = j'`, `c.prev j = i`, `c'.prev j' = i'`, `c.next j = k`, `c'.next j' = k'` | **Yes.** A place in a complex, with its neighbours, and its image in a longer complex |
| 13 | 29 | 2 | 3 | `(W : Projective F)` `(P Q : Fin 3 → F)`<br>`W.Equation P`, `W.Equation Q`, `P 2 ≠ 0`, `Q 2 ≠ 0` | **Yes.** Two affine points of an elliptic curve in projective coordinates |
| 14 | 43 | 14 | 8 | `(s t : R)`<br>`0 ≤ s`, `0 ≤ t`, `s + t = 1` | **Yes.** The weights of a convex combination of two points |
| 15 | 40 | 7 | 0 | `(σ₁₂ : 𝕜 →+* 𝕜₂)` `(σ₂₁ : 𝕜₂ →+* 𝕜)`<br>`RingHomIsometric σ₁₂`, `RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂` (classes) | No. As 3 |
| 16 | 40 | 2 | 0 | `(p : ℕ)`<br>`ExpChar M p`, `ExpChar K p`, `PerfectRing M p` (classes) | No. Conditions on fields of characteristic `p` |
| 17 | 24 | 7 | 0 | `(σ₁₂ : R₁ →+* R₂)` `(σ₂₁ : R₂ →+* R₁)` `(σ₃₂ : R₃ →+* R₂)` `(σ₃₁ : R₃ →+* R₁)`<br>`RingHomInvPair σ₁₂ σ₂₁`, `RingHomInvPair σ₂₁ σ₁₂`, `RingHomCompTriple σ₃₂ σ₂₁ σ₃₁`, `RingHomCompTriple σ₃₁ σ₁₂ σ₃₂` (classes) | No. As 3. **Yes** as the same family (§6) |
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

## 2. What this suggests

- **Start from three hypotheses.** A structure for a pair saves one hypothesis and costs a new name.
- **The number of files tells two kinds apart.** A bundle in one file is usually the author's `variable` block, so the author already
  treats it as an object. A bundle in many files is an idea that nobody has named.
- **Often recurring is not enough.** The ring homomorphism classes (rows 3, 8, 15 and 17) recur the most, and Mathlib writes them out on purpose so that
  type inference can find them. The project owner saw what they have in common: one family of rings with homomorphisms between them. It is a structure now
  (§6). Theorems can be stated with it in place of Mathlib's classes (§7).
- **The best places to look are other people's projects**, not paclib. The clearest candidates are the Sinkhorn scaling and the enumeration in stages, both in Tau Ceti.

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

**Limits.** Hypotheses that say the same in different words are not matched (`n ≠ 0` and `0 < n`). The additive twins made by `to_additive` are left
out, but order duals made by `to_dual` are not. For pairs that are part of a larger bundle, both are listed. `Has a name` can miss a definition that is written another way.

## 4. Running it again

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
`[Field α] [LinearOrder α] [IsStrictOrderedRing α]`. `python3 scripts/bundles/test.py` checks the search on small examples, and CI runs it.
§6 says how to run the search for families.

## 5. Two structures, written by hand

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

## 6. Families: from three rings to any number

Rows 3, 8 and 17 of Mathlib's table looked like bookkeeping for type inference. The project owner's idea (2026-12-28) was to read row 3 as a set of rings
with a homomorphism for every pair, and to ask whether the search could see such generalizations itself.

### The structure

`Paclib/Algebra/Ring/CompTypeclasses.lean` has it, with a preorder that says which pairs have a homomorphism:

```lean
structure RingSystem {I : Type*} [Preorder I] (R : I → Type*) [∀ i, Semiring (R i)] where
  map : ∀ ⦃i j⦄, i ≤ j → R i →+* R j
  map_self : ∀ i, map (le_refl i) = RingHom.id (R i)
  map_comp_map : ∀ ⦃i j k⦄ (hij : i ≤ j) (hjk : j ≤ k), (map hjk).comp (map hij) = map (hij.trans hjk)
```

`CaseStudies/Bundles/Rings.lean` proves for each bundle that its hypotheses hold **exactly when** the homomorphisms are the maps of such a system:

| Bundle | Hypotheses | Preorder (`~` is `≤` both ways) |
|---|---|---|
| `RingHomInvPair` | 1 | `1 ~ 2` |
| `RingHomCompTriple` | 1 | `1 ≤ 2 ≤ 3` |
| Row 3 | 8 | `1 ~ 2 ~ 3` |
| Row 8 | 8 | `1 ~ 2 ≤ 3 ~ 4` |
| Row 17 | 4 | `3 ≤ 1 ~ 2` |

- **When every pair has a homomorphism** (row 3), all of them are isomorphisms, so the system says that the rings are all identified with one ring
  (`Paclib.RingSystem.eq_ofRingEquiv`). The preorder is what allows homomorphisms that go one way only.
- **It is close to something that Mathlib has.** The two laws are those of `DirectedSystem`, which is about functions, and the file has the link. A system is also a
  functor from `I` to semirings.
- **It works together with the classes.** The maps of a system are instances of `RingHomCompTriple` and `RingHomInvPair`, so Mathlib's theorems apply
  to a system as they are (§7).
- **Universes.** A family is one function, so its rings are in one universe. Mathlib lets each ring have its own.

### The tool

`Paclib/Tactic/Families.lean` takes a bundle and tries to read it as a family, in two steps.

1. **Symmetry.** Variables of the same type that the hypotheses do not tell apart become indices. The other variables become functions of the index, so
   `σ₁₂ : R₁ →+* R₂` becomes `σ i j : R i →+* R j`. Hypotheses that are the same up to the index become one law.
2. **Any size.** The indices become any type `I`. A law then has to hold for all indices, so what the bundle does not list has to be proved from it, such as
   `σ₃₂ ∘ σ₁₃ = σ₁₂` for row 3. If that works for all pairs, the law is for all pairs. If not, the pairs for which it works are the pairs `i ≤ j` or
   `i < j` of a preorder or, when that fails too, the pairs `r i j` of some relation.

Laws that follow from the others are listed apart. Lean's kernel then checks that the hypotheses of the bundle hold exactly when the laws hold for the family with two,
three, … members. So the original is always a case of the family.

```lean
#family row8
-- R₁, R₂, R₃, R₄ ↦ any number, a preorder
-- {I : Type} [Preorder I] (R : I → Type u) [(i : I) → Semiring (R i)] (σ : (i j : I) → i ≤ j → R i →+* R j)
--   ∀ (i : I), σ i i ⋯ = RingHom.id (R i)
--   ∀ (i j k : I) (h1 : i ≤ j) (h2 : j ≤ k), RingHomCompTriple (σ i j h1) (σ j k h2) (σ i k ⋯)
-- follows:
--   ∀ (i j : I) (h1 : i ≤ j) (h2 : j ≤ i), RingHomInvPair (σ i j h1) (σ j i h2)
```

This is the structure that was written by hand. Rows 8 and 17 give the same family, so the tool lists them together. Row 3 gives it with all pairs in place
of `i ≤ j`, and the tool does not yet see that this is the case where every `i ≤ j`. Row 9, three different corners of a triangle, becomes `Function.Injective`.

### What it finds in the lists

| | Bundles read | Families | With three or more members | Time |
|---|---|---|---|---|
| Mathlib, three or more hypotheses, in 8 theorems | 509 | 169 | 42 | 45 seconds |
| Tau Ceti, two or more, in 3 theorems | 159 | 34 | 7 | |
| paclib, two or more, in 3 theorems | 11 | 4 | 2 | |

Variants count one by one here, so 509 is the 264 of the first table with their variants. The 169 give 144 different families. 89 are for all pairs, 73 for a preorder and 7 for a relation.

| Theorems | Files | Members | Family |
|---|---|---|---|
| 87 | 21 | 3 and 4 | The system of rings, for rows 8, 17 and other parts of the same lists |
| 69 | 23 | 2 | `P i` is a prime ideal of `A i`, with `A i → A j` for `i ≤ j`, and `P j` lies over `P i`: primes in a tower of rings (row 6) |
| 59 | 10 | 3 | `Function.Injective x` for `x : I → Fin 3` (row 9) |
| 50 | 2 | 2 | `StrictMono x` with every `x i ∈ S` (row 11) |
| 43 | 14 | 2 | `0 ≤ s i`, and `s i + s j = 1` for `i ≠ j` (row 14) |
| 35 | 8 | 2 | Finite measures `μ i`, with `μ i ≪ μ j` for `i < j` (row 19) |
| 32 | 10 | 3 | Row 3 |
| 19 | 1 | 5 | `Monotone x`: five places in a spectral sequence |

In Tau Ceti the tool sees by itself that the rows and the columns play the same part in a Sinkhorn scaling, which had been noticed by hand (§5).

### What it does not do

- **Two members say little about more.** 127 of the 169 families come from bundles with only two members. The kernel checks that the two are a case of the family,
  not that the family is the right one. The weights `s + t = 1` of a convex combination are the clearest example. The tool writes `s i + s j = 1` for every `i ≠ j`, which forces
  each weight to be `1/2` as soon as there are three. The right family is `∑ i, s i = 1`. In the same way, the tower of primes has no law about composing the maps `A i → A j`, because two rings cannot show one.
- **It needs something said twice.** A single map between two rings is not read as a family.
- **It does not see that two families are one** when they are written differently, such as `Semiring` and `CommSemiring`, or row 3 and row 8.
- **It writes no structures.** Which family deserves a name, and with which fields, is for a person to decide.

### Running it

```sh
python3 scripts/bundles/run.py families --min 8 --size 3 /tmp/mathlib.jsonl      # a file from `read` (§4)
lake env lean scripts/bundles/FamilyExamples.lean                               # small examples, which CI checks
```

In a Lean file, `import Paclib.Tactic.Families` and write `#family` with the name of a theorem.

## 7. Theorems for systems of rings, in place of three rings

The project owner asked (2026-12-28) whether the explicit three rings can be generalized away: state each theorem for a `RingSystem`, and keep as hypotheses
only what its proof uses.

**In short.** Yes. The general theorem says everything that the original says, and the original comes back in two lines. What the general theorem cannot do
is find the system by itself when it is used on particular rings. Mathlib's version does that, and paclib can use it, so paclib needs no three-ring
theorems of its own. What is new is in longer chains of rings.

### An example

Two invertible semilinear maps, `M₁ → M₂ → M₃`. The inverse of the composition is the composition of the inverses. Mathlib's hypotheses about the
homomorphisms between the three rings are

```lean
{σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} {σ₂₃ : R₂ →+* R₃} {σ₃₂ : R₃ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₃₁ : R₃ →+* R₁}
[RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [RingHomInvPair σ₂₃ σ₃₂] [RingHomInvPair σ₃₂ σ₂₃]
[RingHomInvPair σ₁₃ σ₃₁] [RingHomInvPair σ₃₁ σ₁₃] [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomCompTriple σ₃₂ σ₂₁ σ₃₁]
```

For a system `S` in which every ring has a map to every other, they are

```lean
{S : RingSystem R} [∀ i j : I, Fact (i ≤ j)]

theorem trans_symm (e : M₁ ≃ₛₗ[S.map hij] M₂) (e' : M₂ ≃ₛₗ[S.map hjk] M₃) :
    (e.trans e').symm = e'.symm.trans e.symm
```

The proof of the original from this one:

```lean
  obtain ⟨S, rfl, rfl, rfl, rfl, rfl, rfl⟩ := row3_iff.1 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩   -- the three rings are a system
  exact trans_symm e e'
```

### Five theorems, both ways

`CaseStudies/Bundles/Semilinear.lean` states five theorems of Mathlib for a system, and proves the originals from them.

| Theorem of Mathlib | Hypotheses on the homomorphisms | For a system | Lines to get it back |
|---|---|---|---|
| `LinearMap.ker_comp_of_ker_eq_bot` | 1 | none | 2 |
| `LinearMap.range_comp` | 4 | 2: two maps are surjective | 2 |
| `ContinuousLinearMap.opNorm_comp_le` | 3 | 2: two maps keep the norm | 2 |
| `LinearEquiv.toLinearMap_symm_comp_eq` | 4 | `i ≤ j` and `j ≤ i` | 2 |
| `LinearEquiv.trans_symm` | 8 | every pair has a map | 2 |

For `range_comp`, Mathlib also assumes that the third map is surjective. In a system that follows, so it is not a hypothesis.

**What the two lines rest on:**

- **One theorem for each arrangement of the rings**, such as `row3_iff`, which says that the hypotheses are a system. It takes 20 to 50 lines, once. Mathlib has 232 theorems
  with a `RingHomCompTriple`, and their rings are arranged in 13 ways (`scripts/bundles/Arrangements.lean`). The four in `Rings.lean` are the arrangements of 195 of
  them (84%). A theorem that lists its hypotheses in another way than the row of the table may still need a variant.
- **A line or two for each arrangement and each kind of ring** that says which order is meant, and that three normed fields are a family of normed fields.

### What the general version cannot do

- **Lean does not see a system in particular rings.** Take two conjugate-linear maps between complex vector spaces. All three rings are `ℂ`, and the homomorphisms are
  conjugation, conjugation and the identity. Mathlib's theorem applies: Lean looks for the three homomorphisms one by one and finds them. For the general one it would have to
  invent an index type, a family and an order for which the first map is conjugation, and there are many. `exact` and `rw` both fail (the last example in the file). With the original
  proved once in two lines, or taken from Mathlib, there is no problem.
- **One universe.** The rings of a family are in one universe. The original for rings in three universes can still be proved, by lifting the rings to a common
  one. A trial for `ker_comp_of_ker_eq_bot`, not kept in the repository, took about 25 lines in place of 2.
- **One kind of ring.** 14 of the 232 theorems have some rings that are commutative and others that need not be, such as `LinearEquiv.arrowCongr_apply`. A family makes all of them the same
  kind, so the general form would lose a little.

### What follows for paclib

- **State theorems for a `RingSystem`.** paclib has no theorem about three explicit rings, and needs none.
- **Do not restate Mathlib's three-ring theorems in the library.** With `RingSystem.instRingHomCompTriple` and `RingSystem.instRingHomInvPair` they apply to a system with nothing
  extra to write, so the general forms are cases of them, and the rule of SPEC §9.1 keeps those out. The five above are a case study.
- **For three rings, the two versions say the same.** Each follows from the other. The general one is shorter to state. Its strength is in results about more rings.

### Chains of any length

Mathlib composes two semilinear maps. For a longer chain it needs a new homomorphism and new instances for each ring. With a system on `ℕ`, one definition covers
all lengths: `RingSystem.chain S f` is the composition `M m → M (m + 1) → ⋯ → M n`.

| In paclib | Mathlib's theorem for two maps |
|---|---|
| `chain_comp_chain`: two chains in a row are one chain | `LinearMap.comp_assoc` |
| `chain_injective`, `chain_surjective`: if each map is | `Function.Injective.comp`, `Function.Surjective.comp` |
| `ker_chain_mono`: the kernels grow along the chain | `LinearMap.ker_le_ker_comp` |
| `ker_chain_eq_of_ker_eq_bot`: after `n` they do not change if the later kernels are trivial | `LinearMap.ker_comp_of_ker_eq_bot` |
| `range_chain`: the range is the image of the range of the first part | `LinearMap.range_comp` |
| `norm_chain_le_prod_Ico_norm_mul_norm`: a chain stretches a vector at most by the product of the norms | `ContinuousLinearMap.opNorm_comp_le` |

Only the homomorphism from each ring to the next has to be surjective, or keep the norm.

### What the tools did

| Tool | On seven theorems of Mathlib about three or four rings |
|---|---|
| `#family` | Finds the system for six, with the right laws and order. For `ker_comp_of_ker_eq_bot` it says "no family", because one triple says nothing twice |
| `#generalize` | Cannot do it. Tried on two of the seven. It turns one constant into one variable, and here three types have to become one function of an index. On `RingHomCompTriple` and `RingHomSurjective` its results were refused by its own rules, and on `RingHomIsometric` it stopped with a kernel error |

So the family of the hypotheses is found, but the general theorem and the way back were written by hand. Since 2026-12-30 a tool writes both (§8).

## 8. The tool that writes the theorems for systems

2026-12-30. The project owner called the ring systems "a case study in generalization" and wanted a tool that writes the general theorems. The test for it was
set beforehand: it has to write the five theorems of §7 by itself.

**In short.** It does, and it also works on every theorem of Mathlib that has a `RingHomCompTriple`.

```lean
import Paclib.Algebra.Ring.CompTypeclasses
import Paclib.Tactic.Gen.System

#generalize LinearMap.range_comp over RingSystem
-- theorem range_comp {I : Type*} [Preorder I] {R : I → Type*} [∀ i, Semiring (R i)] {S : RingSystem R} {i j k : I}
--     {hij : i ≤ j} {hjk : j ≤ k} [RingHomSurjective (S.map hij)] [RingHomSurjective (S.map hjk)] {M M₂ M₃ : Type*}
--     [AddCommMonoid M] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module (R i) M] [Module (R j) M₂] [Module (R k) M₃]
--     (f : M →ₛₗ[S.map hij] M₂) (g : M₂ →ₛₗ[S.map hjk] M₃) :
--     have : RingHomSurjective (S.map (hij.trans hjk)) := .comp (σ₁₂ := S.map hij) (σ₂₃ := S.map hjk);
--       (g ∘ₛₗ f).range = Submodule.map g f.range := SetLike.coe_injective (Set.range_comp g f)

generalize_decl range_comp := LinearMap.range_comp over RingSystem
-- adds `range_comp`, and `range_comp.original`, which is Mathlib's theorem proved from it
```

### How it works

1. **The order.** Ring `i` is below ring `j` if the hypotheses give a homomorphism from `i` to `j`.
2. **The general theorem.** `R₁` becomes `R i`, and `σ₁₂` becomes `S.map hij`. Every `RingHomCompTriple` and `RingHomInvPair` goes, because the laws of the
   system say the same. A hypothesis on a composed homomorphism goes if it follows from those on its parts, as for the third surjectivity of `range_comp`. The proof
   is the proof of the original with the same replacements, so the general theorem does not rest on the original. What the proof does not use is left out.
3. **The way back.** The rings of the original are made into a system on an index type with two to six elements. That needs a proof that all the
   homomorphisms fit together, which the tool finds with the prover of `#family`. It writes this system by itself for any arrangement, so the theorems
   `row3_iff` and the like of §7 are not needed.
4. **The text.** The statement is printed in up to 14 ways, with more or fewer types spelled out, until Lean accepts one and it says the same as the general
   theorem. For the proof the tool takes the text of the original proof from Mathlib's source and tries it on the general statement. If that fails, the proof is a call of the original.

The kernel checks the general theorem and the way back.

### The five theorems

`scripts/gen/SystemExamples.lean`, which CI runs, has the five statements that were written by hand and proves each in one line from the theorem that the tool wrote.
For all five the text comes out too, each with the original's own proof. Two are a little stronger than the ones by hand: `trans_symm` asked for a homomorphism between
*every* two rings of the system, and the tool asks only for those between the three rings of the theorem. `toLinearMap_symm_comp_eq` asks for one homomorphism fewer.

A theorem written as text is a little weaker than what `generalize_decl` adds. For inverse maps it has the instances `[Fact (i ≤ j)] [Fact (j ≤ i)]`, since Lean looks for
`RingHomInvPair` while it reads the statement.

### All of Mathlib

`scripts/gen/systems.py` runs the tool on every theorem of Mathlib that has a `RingHomCompTriple`, which says that one homomorphism is the composition of two others.

| | Theorems |
|---|---|
| Read | 207 (168 about three rings, 32 about four, 7 about five or six) |
| Have a general form, checked by the kernel | 207 |
| The original follows from it | 198 |
| Written as text that Lean accepts | 192 |
| of these, with the original's own proof | 152 |

* **The nine where the original does not follow** have rings of different kinds, for example a commutative semiring and two semirings that need not be commutative. A system has one class for all of its rings, and the tool takes
  the one that the theorem needs most of.
* **The 15 without text** can still be added with `generalize_decl`. Lean cannot read their statements back from any of the ways to print them, mostly because a function such as `comp` stands
  there with only some of its arguments.

What the general theorems lose, and what the tool refuses:

* All rings of a system are in one universe. Mathlib's theorems allow one for each ring.
* A hypothesis on a composed homomorphism goes only if Mathlib has an instance for compositions. It has one for `RingHomSurjective`, but none for `RingHomIsometric`, so
  `Continuous.clm_comp_const` and its like keep their third hypothesis.
* Two different homomorphisms between the same two rings, or one from a ring to itself, are refused, since a preorder has only one arrow between two elements. Three
  homomorphisms of which nobody says that they fit together are refused too.

None of these theorems is in paclib. They restate theorems of Mathlib, and the five of §7 were the case study. The tool is for the day when paclib has theorems of its own on systems.

### Running it

```sh
python3 scripts/gen/systems.py OUT --jobs 5            # OUT/theorems.lean has the texts; about a minute
python3 scripts/gen/systems.py OUT --jobs 5 --pairs    # also theorems about a pair of inverse homomorphisms
lake env lean scripts/gen/SystemExamples.lean
```
