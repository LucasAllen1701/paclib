# Definitions that are cases of one

Found by `paclib common` in Mathlib ([generalize.md](generalize.md)). Each group gets one general definition, and at
least one lemma that is proved once for it and then holds for every member.

## The 30 groups read for the second bar

Picked at random from the 34 kept groups outside `Mathlib.Order`, and marked by Claude. **Worth stating: 21 of 30**,
where the bar was 20. The closest calls among the yeses are 3, 12 and 16, and among the noes 7, 8 and 14. Numbers 27 and 30 do
have a name and lemmas, but the general definition is one of the originals, so they are marked no.

| | Members | Worth stating | The general definition | A shared lemma comes from |
|---|---|---|---|---|
| 1 | `CategoryTheory.Presieve.IsSeparated`, `CategoryTheory.Presieve.IsSheaf` | yes | every covering family has a given property | `CategoryTheory.Presieve.isSeparated_of_le` |
| 2 | `Computation.IsBisimulation`, `Stream'.Seq.IsBisimulation`, `IsDvdSequence` | yes | related values go to related values, as in `Preserves` | `IsDvdSequence.comp` |
| 3 | `WittVector.init`, `WittVector.tail` | yes | the coefficients whose index is in a given relation to `n` | `WittVector.init_init` |
| 4 | `HurwitzZeta.completedHurwitzZetaEven`, `HurwitzZeta.completedHurwitzZetaEven₀` | no | a formula with `Λ` or `Λ₀` in it | `HurwitzZeta.completedHurwitzZetaEven_neg` |
| 5 | `Semiquot.IsPure`, `Set.Subsingleton` | yes | at most one member | `Set.subsingleton_of_subsingleton` |
| 6 | `WeierstrassCurve.b₂`, `WeierstrassCurve.b₆` | no | `a₁ ^ 2 + 4 * a₂` for any two coefficients: they only look alike | `WeierstrassCurve.b₂_of_char_two` |
| 7 | `Polynomial.leadingCoeff`, `Polynomial.trailingCoeff` | no | a coefficient of `p`, which is already `coeff` | `Polynomial.mem_nonZeroDivisors_of_trailingCoeff` |
| 8 | `RootPairing.corootSpan`, `RootPairing.rootSpan` | no | the span of a range, which Mathlib already writes that way | `RootPairing.instFiniteSubtypeMemSubmoduleCorootSpanOfFinite` |
| 9 | `OnePoint.IsBoundedAt`, `OnePoint.IsZeroAt` | yes | a property at a cusp | `OnePoint.IsBoundedAt.smul_iff` |
| 10 | `FirstOrder.Language.linearOrderTheory`, `FirstOrder.Language.partialOrderTheory` | no | a theory with one more sentence | `FirstOrder.Language.instModelPreorderTheoryOfPartialOrderTheory` |
| 11 | `ENat.ceil`, `ENat.floor` | yes | a function to `ℕ`, extended by `⊤ ↦ ⊤` | `ENat.ceil_eq_top` |
| 12 | `ModelWithCorners.IsBoundaryPoint`, `ModelWithCorners.IsInteriorPoint` | yes | a point whose chart lands in a given part of the model | `ModelWithCorners.boundaryPoint_inl` |
| 13 | `Continuous`, `Measurable` | yes | preimages of `o`-sets are `o'`-sets | `Continuous.iterate` |
| 14 | `Ordnode.node4L`, `Ordnode.node4R` | no | a double rotation with any function for the empty case | `Ordnode.Valid'.node4L` |
| 15 | `AddMonoidAlgebra.infDegree`, `AddMonoidAlgebra.supDegree` | yes | the degrees in the support, combined | `AddMonoidAlgebra.supDegree_neg` |
| 16 | `MeasureTheory.Measure.real`, `MeasureTheory.measureUnivNNReal` | yes | a measure with its values converted | `MeasureTheory.measureReal_restrict_apply_self` |
| 17 | `SimpleGraph.maxDegree`, `SimpleGraph.minDegree` | yes | an extreme degree of a graph | `SimpleGraph.Iso.maxDegree_eq` |
| 18 | `IsClosedMap`, `IsOpenMap` | yes | images of `o`-sets are `o'`-sets | `IsClosedMap.comp` |
| 19 | `Int.ModEq`, `Nat.ModEq` | yes | congruence in any type with `%` | `Int.ModEq.symm` |
| 20 | `LieIdeal.lcs`, `LieSubmodule.lcs` | yes | repeated brackets with an ideal, from any start | `LieIdeal.lcs_succ` |
| 21 | `WeierstrassCurve.Jacobian.add`, `WeierstrassCurve.Projective.add` | yes | addition of points, by doubling or adding | `WeierstrassCurve.Jacobian.add_self` |
| 22 | `SimpleGraph.CliqueFreeOn`, `SimpleGraph.IndepSetFreeOn` | yes | no `n`-set of a given kind inside `s` | `SimpleGraph.CliqueFreeOn.subset` |
| 23 | `MeasureTheory.Measure.AbsolutelyContinuous`, `MeasureTheory.VectorMeasure.AbsolutelyContinuous` | yes | null sets of one are null for the other | `MeasureTheory.Measure.AbsolutelyContinuous.trans` |
| 24 | `IsCountablyCompact`, `IsLindelof` | yes | compactness for a given kind of filter | `IsCountablyCompact.of_isClosed_subset` |
| 25 | `Dynamics.coverEntropy`, `Dynamics.coverEntropyInf` | yes | the supremum over all entourages | `Dynamics.coverEntropy_antitone` |
| 26 | `HurwitzZeta.completedCosZeta`, `HurwitzZeta.completedCosZeta₀` | no | a formula with `Λ` or `Λ₀` in it | `HurwitzZeta.completedCosZeta_neg` |
| 27 | `CategoryTheory.ShortComplex.homologyMap`, `CategoryTheory.ShortComplex.homologyMap'` | no | it is `homologyMap'` itself, so nothing new | `CategoryTheory.ShortComplex.Homotopy.homologyMap'_congr` |
| 28 | `AddLeftMono`, `AddLeftStrictMono` | yes | adding on the left respects a relation | `add_lt_add_right` |
| 29 | `SummationFilter.symmetricIcc`, `SummationFilter.symmetricIco`, `SummationFilter.symmetricIoc`, `SummationFilter.symmetricIoo` | yes | growing symmetric intervals of a given kind | `SummationFilter.instNeBotSymmetricIcc` |
| 30 | `CategoryTheory.MonoidalClosed.id`, `CategoryTheory.curryRightUnitorHom` | no | both are the same definition already, so nothing new | `CategoryTheory.MonoidalClosed.curry'_id` |

## The other kept groups

Not read for the bar.

| Members | A shared lemma comes from |
|---|---|
| `Matrix.IsHermitian`, `Matrix.IsSymm` | `Matrix.IsSymm.transpose` |
| `divp`, `normalize` | `normalize_associated` |
| `MulLeftMono`, `MulLeftStrictMono` | `mul_lt_mul_right` |
| `ProbabilityTheory.cauchyMeasure`, `ProbabilityTheory.gaussianReal` | `ProbabilityTheory.cauchyMeasure_zero_scale` |

## In `Mathlib.Order`

The search was developed on these files. Several pairs are order duals, which Mathlib already
translates into each other.

| Members | A shared lemma comes from |
|---|---|
| `IsGLB`, `IsLUB` | `IsGLB.mono` |
| `Set.uIcc`, `Set.uIoc`, `Set.uIoo` | `Set.uIcc_comm` |
| `AntitoneOn`, `MonotoneOn`, `StrictAntiOn`, `StrictMonoOn` | `AntitoneOn.mono` |
| `Antitone`, `Monotone`, `StrictAnti`, `StrictMono` | `Antitone.comp` |
| `CountableInfClosed`, `CountableSupClosed` | `CountableInfClosed.iInter` |
| `Order.IsExtent`, `Order.IsIntent` | `Order.IsExtent.inter` |
| `IsRelLowerSet`, `IsRelUpperSet` | `IsRelLowerSet.iUnion` |
| `IsCofinalFor`, `IsCoinitialFor` | `isCofinalFor_or_isCofinalFor_of_directedOn_union` |
| `InfClosed`, `SupClosed` | `infClosed_iInter` |
| `AntivaryOn`, `MonovaryOn` | `AntivaryOn.subset` |
| `LeftOrdContinuous`, `RightOrdContinuous` | `LeftOrdContinuous.comp` |
| `IsLowerSet`, `IsUpperSet` | `isLowerSet_iInter` |
| `Antivary`, `Monovary` | `Antivary.comp_right` |

## The general definitions of the 30

`Paclib.General` is the general definition itself.

1. `CategoryTheory.Presieve.IsSeparated`, `CategoryTheory.Presieve.IsSheaf`

   ```lean
   fun C [CategoryTheory.Category.{u_2, u_1} C] J isSeparatedFor P => ∀ ⦃X : C⦄, ∀ S ∈ J X, isSeparatedFor P S.arrows
   -- CategoryTheory.Presieve.isSeparated_of_le
   ∀ {C : Type u} [inst : CategoryTheory.Category.{v, u} C]
     (isSeparatedFor : {X : C} → CategoryTheory.Functor Cᵒᵖ (Type w) → CategoryTheory.Presieve X → Prop)
     (P : CategoryTheory.Functor Cᵒᵖ (Type w)) {J₁ J₂ : CategoryTheory.GrothendieckTopology C},
     J₁ ≤ J₂ → Paclib.General C J₂ isSeparatedFor P → Paclib.General C J₁ isSeparatedFor P
   ```

2. `Computation.IsBisimulation`, `Stream'.Seq.IsBisimulation`, `IsDvdSequence`

   ```lean
   fun α R A bisimO destruct => ∀ ⦃s₁ s₂ : α⦄, R s₁ s₂ → bisimO (destruct s₁) (destruct s₂)
   -- IsDvdSequence.comp
   ∀ {α : Type u_1} (dvd : α → α → Prop) {β : Type u_2} (dvd2 : β → β → Prop) {γ : Type u_3} (dvd3 : γ → γ → Prop)
     {f : α → β} {g : β → γ},
     Paclib.General α dvd β dvd2 f → Paclib.General β dvd2 γ dvd3 g → Paclib.General α dvd γ dvd3 (g ∘ f)
   ```

3. `WittVector.init`, `WittVector.tail`

   ```lean
   fun p R [CommRing R] lt n x => WittVector.select (fun i => lt i n) x
   -- WittVector.init_init
   ∀ (lt : ℕ → ℕ → Prop) [inst : (n m : ℕ) → Decidable (lt n m)] {p : ℕ} {R : Type u_1} [inst : CommRing R]
     (x : WittVector p R) (n : ℕ), Paclib.General p R lt n (Paclib.General p R lt n x) = Paclib.General p R lt n x
   ```

4. `HurwitzZeta.completedHurwitzZetaEven`, `HurwitzZeta.completedHurwitzZetaEven₀`

   ```lean
   fun Λ a s => Λ (HurwitzZeta.hurwitzEvenFEPair a) (s / 2) / 2
   -- HurwitzZeta.completedHurwitzZetaEven_neg
   ∀ (Λ : WeakFEPair ℂ → ℂ → ℂ) (a : UnitAddCircle) (s : ℂ), Paclib.General Λ (-a) s = Paclib.General Λ a s
   ```

5. `Semiquot.IsPure`, `Set.Subsingleton`

   ```lean
   fun α A [Membership α A] q => ∀ a ∈ q, ∀ b ∈ q, a = b
   -- Set.subsingleton_of_subsingleton
   ∀ (A : Type w) {α : Type u} [Subsingleton α] [inst : Membership α A] {s : A}, Paclib.General α A s
   ```

6. `WeierstrassCurve.b₂`, `WeierstrassCurve.b₆`

   ```lean
   fun R [CommRing R] a₁ W [Ring R] a₂ => a₁ W ^ 2 + 4 * a₂ W
   -- WeierstrassCurve.b₂_of_char_two
   ∀ {R : Type u} [inst : CommRing R] [CharP R 2] (a₁ a₂ : WeierstrassCurve R → R) (W : WeierstrassCurve R),
     Paclib.General R a₁ W a₂ = a₁ W ^ 2
   ```

7. `Polynomial.leadingCoeff`, `Polynomial.trailingCoeff`

   ```lean
   fun R [Semiring R] p natDegree => p.coeff (natDegree p)
   -- Polynomial.mem_nonZeroDivisors_of_trailingCoeff
   ∀ {R : Type u} [inst : CommRing R] (natTrailingDegree : Polynomial R → ℕ) {p : Polynomial R},
     Paclib.General R p natTrailingDegree ∈ nonZeroDivisors R → p ∈ nonZeroDivisors (Polynomial R)
   ```

8. `RootPairing.corootSpan`, `RootPairing.rootSpan`

   ```lean
   fun S N [CommRing S] [AddCommGroup N] [Module S N] ι R M N2 [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N2]
       [Module R N2] coroot P =>
     Submodule.span S (Set.range ⇑(coroot P))
   -- RootPairing.instFiniteSubtypeMemSubmoduleCorootSpanOfFinite
   ∀ {ι : Type u_1} [Finite ι] {R : Type u_2} [inst : CommRing R] {M : Type u_4} [inst_1 : AddCommGroup M]
     [inst_2 : Module R M] {N : Type u_5} [inst_3 : AddCommGroup N] [inst_4 : Module R N]
     (coroot : RootPairing ι R M N → ι ↪ N) (P : RootPairing ι R M N) (S : Type u_6) [inst_5 : CommRing S]
     [inst_6 : Module S N], Module.Finite S ↥(Paclib.General S N ι R M N coroot P)
   ```

9. `OnePoint.IsBoundedAt`, `OnePoint.IsZeroAt`

   ```lean
   fun c isBoundedAtImInfty k f =>
     ∀ (g : GL (Fin 2) ℝ), g • OnePoint.infty = c → isBoundedAtImInfty (SlashAction.map k g f)
   -- OnePoint.IsBoundedAt.smul_iff
   ∀ (isBoundedAtImInfty : (UpperHalfPlane → ℂ) → Prop) {c : OnePoint ℝ} {f : UpperHalfPlane → ℂ} {k : ℤ}
     {g : GL (Fin 2) ℝ},
     Paclib.General (g • c) isBoundedAtImInfty k f ↔ Paclib.General c isBoundedAtImInfty k (SlashAction.map k g f)
   ```

10. `FirstOrder.Language.linearOrderTheory`, `FirstOrder.Language.partialOrderTheory`

   ```lean
   fun L total [L.IsOrdered] partialOrderTheory => insert (total FirstOrder.Language.leSymb) (partialOrderTheory L)
   -- FirstOrder.Language.instModelPreorderTheoryOfPartialOrderTheory
   ∀ (antisymmetric : {L : FirstOrder.Language} → L.Relations 2 → L.Sentence)
     (preorderTheory : (L : FirstOrder.Language) → [L.IsOrdered] → L.Theory) (L : FirstOrder.Language) [inst : L.IsOrdered]
     {M : Type w'} [inst_1 : L.Structure M] [h : M ⊨ Paclib.General L antisymmetric preorderTheory], M ⊨ preorderTheory L
   ```

11. `ENat.ceil`, `ENat.floor`

   ```lean
   fun x ceil =>
     match x with
     | none => ⊤
     | some r => ↑(ceil r)
   -- ENat.ceil_eq_top
   ∀ (ceil : NNReal → ℕ) {r : ENNReal}, Paclib.General r ceil = ⊤ ↔ r = ⊤
   ```

12. `ModelWithCorners.IsBoundaryPoint`, `ModelWithCorners.IsInteriorPoint`

   ```lean
   fun E frontier H 𝕜 [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] I M
       [TopologicalSpace M] [ChartedSpace H M] x =>
     ↑(extChartAt I x) x ∈ frontier (Set.range ↑I)
   -- ModelWithCorners.boundaryPoint_inl
   ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} [inst_1 : NormedAddCommGroup E]
     [inst_2 : NormedSpace 𝕜 E] (frontier : Set E → Set E) {H : Type u_3} [inst_3 : TopologicalSpace H]
     {I : ModelWithCorners 𝕜 E H} {M : Type u_4} [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace H M] {M' : Type u_5}
     [inst_6 : TopologicalSpace M'] [inst_7 : ChartedSpace H M'] (x : M),
     Paclib.General E frontier H 𝕜 I M x → Paclib.General E frontier H 𝕜 I (M ⊕ M') (Sum.inl x)
   ```

13. `Continuous`, `Measurable`

   ```lean
   fun Y isOpen X isOpen2 f => ∀ (s : Set Y), isOpen s → isOpen2 (f ⁻¹' s)
   -- Continuous.iterate
   ∀ {X : Type u_1} (isOpen : Set X → Prop) {f : X → X},
     Paclib.General X isOpen X isOpen f → ∀ (n : ℕ), Paclib.General X isOpen X isOpen f^[n]
   ```

14. `Ordnode.node4L`, `Ordnode.node4R`

   ```lean
   fun α x x2 x3 x4 x5 node3L =>
     match x, x2, x3, x4, x5 with
     | l, x, Ordnode.node size ml y mr, z, r => (l.node' x ml).node' y (mr.node' z r)
     | l, x, Ordnode.nil, z, r => node3L l x Ordnode.nil z r
   -- Ordnode.Valid'.node4L
   ∀ {α : Type u_1} [inst : Preorder α] (node3L : Ordnode α → α → Ordnode α → α → Ordnode α → Ordnode α) {l : Ordnode α}
     {x : α} {m : Ordnode α} {y : α} {r : Ordnode α} {o₁ : WithBot α} {o₂ : WithTop α},
     Ordnode.Valid' o₁ l ↑x →
       Ordnode.Valid' (↑x) m ↑y →
         Ordnode.Valid' (↑y) r o₂ →
           0 < m.size →
             l.size = 0 ∧ m.size = 1 ∧ r.size ≤ 1 ∨
                 0 < l.size ∧
                   Ordnode.ratio * r.size ≤ m.size ∧
                     Ordnode.delta * l.size ≤ m.size + r.size ∧
                       3 * (m.size + r.size) ≤ 16 * l.size + 9 ∧ m.size ≤ Ordnode.delta * r.size →
               Ordnode.Valid' o₁ (Paclib.General α l x m y r node3L) o₂
   ```

15. `AddMonoidAlgebra.infDegree`, `AddMonoidAlgebra.supDegree`

   ```lean
   fun A T inf R [Semiring R] f D => inf f.coeff.support D
   -- AddMonoidAlgebra.supDegree_neg
   ∀ {R' : Type u_2} [inst : Ring R'] {A : Type u_3} {B : Type u_5} (sup : Finset A → (A → B) → B) {D : A → B}
     {f : AddMonoidAlgebra R' A}, Paclib.General A B sup R' (-f) D = Paclib.General A B sup R' f D
   ```

16. `MeasureTheory.Measure.real`, `MeasureTheory.measureUnivNNReal`

   ```lean
   fun A toReal α [MeasurableSpace α] μ s => toReal (μ s)
   -- MeasureTheory.measureReal_restrict_apply_self
   ∀ (A : Type) (toReal : ENNReal → A) {α : Type u_1} {x : MeasurableSpace α} {μ : MeasureTheory.Measure α} (s : Set α),
     Paclib.General A toReal α (μ.restrict s) s = Paclib.General A toReal α μ s
   ```

17. `SimpleGraph.maxDegree`, `SimpleGraph.minDegree`

   ```lean
   fun A unbotD max V G [DecidableRel G.Adj] [Fintype V] => unbotD 0 (max (Finset.image (fun v => G.degree v) Finset.univ))
   -- SimpleGraph.Iso.maxDegree_eq
   ∀ (A : Type) (unbotD : ℕ → A → ℕ) (max : Finset ℕ → A) {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V}
     [inst_1 : DecidableRel G.Adj] {W : Type u_2} [inst_2 : Fintype W] {G' : SimpleGraph W} [inst_3 : DecidableRel G'.Adj]
     (f : G ≃g G'), Paclib.General A unbotD max V G = Paclib.General A unbotD max W G'
   ```

18. `IsClosedMap`, `IsOpenMap`

   ```lean
   fun X isClosed Y isClosed2 f => ∀ (U : Set X), isClosed U → isClosed2 (f '' U)
   -- IsClosedMap.comp
   ∀ {X : Type u_1} (isClosed : Set X → Prop) {Y : Type u_2} (isClosed2 : Set Y → Prop) {Z : Type u_3}
     (isClosed3 : Set Z → Prop) {f : X → Y} {g : Y → Z},
     Paclib.General Y isClosed2 Z isClosed3 g →
       Paclib.General X isClosed Y isClosed2 f → Paclib.General X isClosed Z isClosed3 (g ∘ f)
   ```

19. `Int.ModEq`, `Nat.ModEq`

   ```lean
   fun A [Mod A] a n b => a % n = b % n
   -- Int.ModEq.symm
   ∀ (A : Type) [inst : Mod A] {n a b : A}, Paclib.General A a n b → Paclib.General A b n a
   ```

20. `LieIdeal.lcs`, `LieSubmodule.lcs`

   ```lean
   fun R L M [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieAlgebra R L] I k a =>
     (fun N => ⁅I, N⁆)^[k] a
   -- LieIdeal.lcs_succ
   ∀ {R : Type u_1} [inst : CommRing R] {L : Type u_2} [inst_1 : LieRing L] [inst_2 : LieAlgebra R L] (I : LieIdeal R L)
     (M : Type u_3) [inst_3 : AddCommGroup M] [inst_4 : Module R M] [inst_5 : LieRingModule L M] (top : LieSubmodule R L M)
     (k : ℕ), Paclib.General R L M I (k + 1) top = ⁅I, Paclib.General R L M I k top⁆
   ```

21. `WeierstrassCurve.Jacobian.add`, `WeierstrassCurve.Projective.add`

   ```lean
   fun R [Setoid (Fin 3 → R)] P Q A dblXYZ W' addXYZ a => (if P ≈ Q then dblXYZ W' P else addXYZ W' P Q) a
   -- WeierstrassCurve.Jacobian.add_self
   ∀ (A : Type w) {R : Type r} [inst : CommRing R] (dblXYZ : A → (Fin 3 → R) → Fin 3 → R)
     (addXYZ : A → (Fin 3 → R) → (Fin 3 → R) → Fin 3 → R) {W' : A} (P : Fin 3 → R),
     (fun a => Paclib.General R P P A dblXYZ W' addXYZ a) = dblXYZ W' P
   ```

22. `SimpleGraph.CliqueFreeOn`, `SimpleGraph.IndepSetFreeOn`

   ```lean
   fun α s isNClique G n => ∀ ⦃t : Finset α⦄, ↑t ⊆ s → ¬isNClique G n t
   -- SimpleGraph.CliqueFreeOn.subset
   ∀ {α : Type u_1} (isNClique : SimpleGraph α → ℕ → Finset α → Prop) (G : SimpleGraph α) {s₁ s₂ : Set α} {n : ℕ},
     s₁ ⊆ s₂ → Paclib.General α s₂ isNClique G n → Paclib.General α s₁ isNClique G n
   ```

23. `MeasureTheory.Measure.AbsolutelyContinuous`, `MeasureTheory.VectorMeasure.AbsolutelyContinuous`

   ```lean
   fun α N A [FunLike A (Set α) N] ν [Zero N] M A2 [FunLike A2 (Set α) M] μ [Zero M] => ∀ ⦃s : Set α⦄, ν s = 0 → μ s = 0
   -- MeasureTheory.Measure.AbsolutelyContinuous.trans
   ∀ (A : Type w) [inst : Semiring A] (A2 : Type w_1) {α : Type u_1} [inst_1 : FunLike A2 (Set α) A] {μ₁ μ₂ μ₃ : A2},
     Paclib.General α A A2 μ₂ A A2 μ₁ → Paclib.General α A A2 μ₃ A A2 μ₂ → Paclib.General α A A2 μ₃ A A2 μ₁
   ```

24. `IsCountablyCompact`, `IsLindelof`

   ```lean
   fun E isCountablyGenerated A [TopologicalSpace E] =>
     ∀ ⦃f : Filter E⦄ [f.NeBot] [isCountablyGenerated f], f ≤ Filter.principal A → ∃ a ∈ A, ClusterPt a f
   -- IsCountablyCompact.of_isClosed_subset
   ∀ {E : Type u_2} [inst : TopologicalSpace E] (isCountablyGenerated : Filter E → Prop) {A B : Set E},
     Paclib.General E isCountablyGenerated A → IsClosed B → B ⊆ A → Paclib.General E isCountablyGenerated B
   ```

25. `Dynamics.coverEntropy`, `Dynamics.coverEntropyInf`

   ```lean
   fun X [UniformSpace X] coverEntropyEntourage T F => ⨆ U ∈ uniformity X, coverEntropyEntourage T F U
   -- Dynamics.coverEntropy_antitone
   ∀ {X : Type u_1} (coverEntropyEntourage : (X → X) → Set X → SetRel X X → EReal) (T : X → X) (F : Set X),
     Antitone fun u => Paclib.General X coverEntropyEntourage T F
   ```

26. `HurwitzZeta.completedCosZeta`, `HurwitzZeta.completedCosZeta₀`

   ```lean
   fun Λ a s => Λ (HurwitzZeta.hurwitzEvenFEPair a).symm (s / 2) / 2
   -- HurwitzZeta.completedCosZeta_neg
   ∀ (Λ : WeakFEPair ℂ → ℂ → ℂ) (a : UnitAddCircle) (s : ℂ), Paclib.General Λ (-a) s = Paclib.General Λ a s
   ```

27. `CategoryTheory.ShortComplex.homologyMap`, `CategoryTheory.ShortComplex.homologyMap'`

   ```lean
   fun C [CategoryTheory.Category.{u_2, u_1} C] [CategoryTheory.Limits.HasZeroMorphisms C] S₁ S₂ φ h₁ h₂ =>
     CategoryTheory.ShortComplex.leftHomologyMap' φ h₁.left h₂.left
   -- CategoryTheory.ShortComplex.Homotopy.homologyMap'_congr
   ∀ {C : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C] [inst_1 : CategoryTheory.Preadditive C]
     {S₁ S₂ : CategoryTheory.ShortComplex C} {φ₁ φ₂ : S₁ ⟶ S₂} (h : CategoryTheory.ShortComplex.Homotopy φ₁ φ₂)
     (h₁ : S₁.HomologyData) (h₂ : S₂.HomologyData), Paclib.General C S₁ S₂ φ₁ h₁ h₂ = Paclib.General C S₁ S₂ φ₂ h₁ h₂
   ```

28. `AddLeftMono`, `AddLeftStrictMono`

   ```lean
   fun M [Add M] le => CovariantClass M M (fun x1 x2 => x1 + x2) fun x1 x2 => le x1 x2
   -- add_lt_add_right
   ∀ {α : Type u_1} [inst : Add α] (lt : α → α → Prop) [Paclib.General α lt] {b c : α},
     lt b c → ∀ (a : α), lt (a + b) (a + c)
   ```

29. `SummationFilter.symmetricIcc`, `SummationFilter.symmetricIco`, `SummationFilter.symmetricIoc`, `SummationFilter.symmetricIoo`

   ```lean
   fun G icc [Neg G] [Preorder G] => { filter := Filter.map (fun g => icc (-g) g) Filter.atTop }
   -- SummationFilter.instNeBotSymmetricIcc
   ∀ (G : Type u_1) [inst : Neg G] [inst_1 : Preorder G] [Filter.atTop.NeBot] (icc : G → G → Finset G),
     (Paclib.General G icc).NeBot
   ```

30. `CategoryTheory.MonoidalClosed.id`, `CategoryTheory.curryRightUnitorHom`

   ```lean
   fun C [CategoryTheory.Category.{u_2, u_1} C] [CategoryTheory.MonoidalCategory C] x [CategoryTheory.Closed x] =>
     CategoryTheory.MonoidalClosed.curry (CategoryTheory.MonoidalCategoryStruct.rightUnitor x).hom
   -- CategoryTheory.MonoidalClosed.curry'_id
   ∀ {C : Type u} [inst : CategoryTheory.Category.{v, u} C] [inst_1 : CategoryTheory.MonoidalCategory C] (X : C)
     [inst_2 : CategoryTheory.Closed X],
     CategoryTheory.MonoidalClosed.curry' (CategoryTheory.CategoryStruct.id X) = Paclib.General C X
   ```
