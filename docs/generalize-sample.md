# The 30 results that were read

Picked at random from the 339 `general` results of the held-out run ([generalize.md](generalize.md)), and marked
by Claude. **Worth stating: 13 of 30** (14 if number 5 is counted, which has no new hypothesis but only
replaces a proof).

| | Theorem | Replaced | Worth stating | The new hypotheses |
|---|---|---|---|---|
| 1 | `AlgebraicGeometry.Spec.fromSpecStalk_eq` | `CategoryTheory.CategoryStruct.comp` | yes | `Spec.map` turns `comp` around |
| 2 | `contractLeft_assoc_coevaluation` | `LinearMap` | no | steps of the proof |
| 3 | `Algebra.adjoin_insert_zero` | `insert` | no | the theorem for `(n : ℕ)` instead of `0` |
| 4 | `Finset.insert_Ico_left_eq_Ico_pred_of_not_isMin` | `LE.le` | no | the same fact for `Set` |
| 5 | `AlgebraicGeometry.Scheme.fromSpecStalk_app` | `le_top` | no | `le_top` is a proof, so replacing it says nothing; counted by the letter of the bar |
| 6 | `SSet.N.iSup_subcomplex_eq_top` | `@SSet.S.subcomplex` | yes | each simplex lies in its `subcomplex` |
| 7 | `OrderIso.isLUB_image'` | `Set.image` | no | the same fact with `f.symm` |
| 8 | `RingHom.surjective_localRingHom_of_surjective` | `R →+* S` | no | a step of the proof |
| 9 | `le_sSup_iff_of_directedOn` | `DirectedOn fun x1 x2 => x1 ≤ x2` | yes | `directedOn s` gives `Directed` |
| 10 | `ModuleCat.biproductIsoPi_inv_comp_π_apply` | `CategoryTheory.Iso.inv` | no | the same fact before applying to `x` |
| 11 | `Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_insert` | `insert` | yes | `x ∈ insert x s` and `s ⊆ insert x s` |
| 12 | `AlgebraicGeometry.Scheme.Spec_stalkClosedPointTo_fromSpecStalk` | `AlgebraicGeometry.Scheme.fromSpecStalk` | yes | agrees with the affine version |
| 13 | `SSet.N.ext_iff` | `SSet` | no | the theorem itself |
| 14 | `Algebra.IsEffective.of_section` | `S →ₐ[R] R` | yes | `map (a ⊗ b) = g a ⊗ b` |
| 15 | `MulAction.isPretransitive_compHom` | `E →* F` | yes | `e • x = f e • x`, for any type of maps |
| 16 | `OrderIso.isGLB_preimage'` | `IsGLB` | no | the same fact with `f` in place of `f.symm` |
| 17 | `contractLeft_assoc_coevaluation'` | `LinearEquiv.toLinearMap` | no | the theorem on a basis |
| 18 | `AddSemiconjBy.addConj_iff` | `Neg.neg` | yes | `a + neg b + b = a` |
| 19 | `OrderIso.isLUB_image'` | `IsLUB` | no | the same fact with `f.symm` |
| 20 | `GromovHausdorff.HD_below_aux2` | `Sum.inr` | yes | no hypothesis: any map `Y → X ⊕ Y` |
| 21 | `Finset.Ici_succ_eq_Ioi_of_not_isMax` | `Finset.Ici` | yes | `↑(ici a) = Set.Ici a` |
| 22 | `contractLeft_assoc_coevaluation` | `TensorProduct K V (Module.Dual K V)` | no | the theorem on a basis |
| 23 | `AlgebraicGeometry.Scheme.fromSpecStalk_app` | `@AlgebraicGeometry.Scheme.Hom.toLRSHom'` | no | the theorem itself |
| 24 | `Ideal.le_of_map_algebraMap_le` | `R →+* S` | yes | membership in the image of an ideal |
| 25 | `Algebra.TensorProduct.includeLeftSubRight_zero_of_mem_range` | `@algebraMap R S` | yes | `algebraMap r = r • 1` |
| 26 | `Algebra.IsEffective.eqLocus_includeLeft_includeRight` | `SetLike.coe` | no | a step of the proof |
| 27 | `Algebra.IsEffective.eqLocus_includeLeft_includeRight` | `TensorProduct R S S` | no | steps of the proof |
| 28 | `contractLeft_assoc_coevaluation'` | `contractLeft K V` | no | the theorem on a basis |
| 29 | `VectorField.lieBracketWithin_of_mem_nhdsWithin` | `UniqueDiffWithinAt 𝕜` | yes | the derivative within `s` and within `t` agree |
| 30 | `Algebra.IsEffective.eqLocus_includeLeft_includeRight` | `AlgHom.toRingHom` | no | steps of the proof |

## The statements

1. `AlgebraicGeometry.Spec.fromSpecStalk_eq`

   ```lean
   ∀ (comp : {X Y Z : CommRingCat} → (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)),
     (∀ {R S T : CommRingCat} (f : R ⟶ S) (g : S ⟶ T),
         AlgebraicGeometry.Spec.map (comp f g) =
           CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Spec.map g) (AlgebraicGeometry.Spec.map f)) →
       ∀ (R : CommRingCat) (x : ↥(AlgebraicGeometry.Spec R)),
         (AlgebraicGeometry.Spec R).fromSpecStalk x =
           AlgebraicGeometry.Spec.map
             (comp (AlgebraicGeometry.Scheme.ΓSpecIso R).inv ((AlgebraicGeometry.Spec R).presheaf.germ ⊤ x trivial))
   ```

2. `contractLeft_assoc_coevaluation`

   ```lean
   ∀ (K : Type u) [inst : Field K]
     (linearMap :
       (K →+* K) →
         (M M₂ : Type (max u v)) →
           [inst_1 : AddCommMonoid M] → [inst_2 : AddCommMonoid M₂] → [Module K M] → [Module K M₂] → Type (max u v))
     (V : Type v) [inst_1 : AddCommGroup V] [inst_2 : Module K V] [inst_3 : FiniteDimensional K V]
     [inst_4 :
       FunLike (linearMap (RingHom.id K) (Module.Dual K V) (K →ₗ[K] TensorProduct K K (Module.Dual K V))) (Module.Dual K V)
         (K →ₗ[K] TensorProduct K K (Module.Dual K V))]
     (comp : linearMap (RingHom.id K) (TensorProduct K (Module.Dual K V) K) (TensorProduct K K (Module.Dual K V)))
     (comp2 : linearMap (RingHom.id K) (TensorProduct K (Module.Dual K V) K) (TensorProduct K K (Module.Dual K V)))
     (compr₂ₛₗ compr₂ₛₗ2 : linearMap (RingHom.id K) (Module.Dual K V) (K →ₗ[K] TensorProduct K K (Module.Dual K V))),
     (compr₂ₛₗ = compr₂ₛₗ2 → comp = comp2) →
       (∀ (b : Module.Basis (↑(Module.Basis.ofVectorSpaceIndex K V)) K (Module.Dual K V)),
           (∀ (i : ↑(Module.Basis.ofVectorSpaceIndex K V)), compr₂ₛₗ (b i) = compr₂ₛₗ2 (b i)) → compr₂ₛₗ = compr₂ₛₗ2) →
         (let this := Classical.decEq ↑(Module.Basis.ofVectorSpaceIndex K V);
           ∀ (j : ↑(Module.Basis.ofVectorSpaceIndex K V)),
             (compr₂ₛₗ ((Module.Basis.ofVectorSpace K V).dualBasis j)) 1 =
               (compr₂ₛₗ2 ((Module.Basis.ofVectorSpace K V).dualBasis j)) 1) →
           comp = comp2
   ```

3. `Algebra.adjoin_insert_zero`

   ```lean
   ∀ (R : Type uR) [inst : CommSemiring R] {A : Type uA} [inst_1 : Semiring A] [inst_2 : Algebra R A]
     (insert : A → Set A → Set A),
     (∀ (n : ℕ) (s : Set A), Algebra.adjoin R (insert (↑n) s) = Algebra.adjoin R s) →
       ∀ (s : Set A), Algebra.adjoin R (insert 0 s) = Algebra.adjoin R s
   ```

4. `Finset.insert_Ico_left_eq_Ico_pred_of_not_isMin`

   ```lean
   ∀ {α : Type u_1} [inst : LinearOrder α] [inst_1 : LocallyFiniteOrder α] [inst_2 : PredOrder α] (le : α → α → Prop),
     (∀ {a b : α}, le b a → ¬IsMin b → insert (Order.pred b) (Set.Ico b a) = Set.Ico (Order.pred b) a) →
       ∀ {a b : α}, le a b → ¬IsMin a → insert (Order.pred a) (Finset.Ico a b) = Finset.Ico (Order.pred a) b
   ```

5. `AlgebraicGeometry.Scheme.fromSpecStalk_app`

   ```lean
   ∀ {X : AlgebraicGeometry.Scheme} {U : X.Opens} {x : ↥X}
     (le_top : ∀ {a : (AlgebraicGeometry.Spec (X.presheaf.stalk x)).Opens}, a ≤ ⊤) (hxU : x ∈ U),
     AlgebraicGeometry.Scheme.Hom.app (X.fromSpecStalk x) U =
       CategoryTheory.CategoryStruct.comp (X.presheaf.germ U x hxU)
         (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (X.presheaf.stalk x)).inv
           ((AlgebraicGeometry.Spec (X.presheaf.stalk x)).presheaf.map (CategoryTheory.homOfLE ⋯).op))
   ```

6. `SSet.N.iSup_subcomplex_eq_top`

   ```lean
   ∀ (subcomplex : {X : SSet} → X.S → X.Subcomplex),
     (∀ (X : SSet) (d : ℕ) (s : X.obj (Opposite.op { len := d })) (hs : s ∈ X.nonDegenerate d),
         SSet.Subcomplex.ofSimplex ↑⟨d, ⟨s, hs⟩⟩.snd ≤ subcomplex (SSet.N.mk s hs).toS) →
       ∀ (X : SSet), ⨆ s, subcomplex s.toS = ⊤
   ```

7. `OrderIso.isLUB_image'`

   ```lean
   ∀ {α : Type u_1} [inst : Preorder α] {β : Type u_2} [inst_1 : Preorder β] (image : (α → β) → Set α → Set β)
     (f : α ≃o β),
     (∀ {s : Set α} {x : β}, IsLUB (image (⇑f) s) x ↔ IsLUB s (f.symm x)) →
       ∀ {s : Set α} {x : α}, IsLUB (image (⇑f) s) (f x) ↔ IsLUB s x
   ```

8. `RingHom.surjective_localRingHom_of_surjective`

   ```lean
   ∀ (A : Type w) {R : Type u} [inst : CommRing R] {S : Type u} [inst_1 : CommRing S] [inst_2 : FunLike A R S]
     (h_instRingHomClass : RingHomClass A R S) (f : A)
     (localRingHom :
       (I : Ideal R) →
         [hI : I.IsPrime] →
           (J : Ideal S) → [inst_3 : J.IsPrime] → I = Ideal.comap f J → Localization.AtPrime I →+* Localization.AtPrime J),
     Function.Surjective ⇑f →
       ∀ (P : Ideal S) [inst_3 : P.IsPrime],
         (Function.Surjective ⇑f →
             IsLocalization (Submonoid.map f (Ideal.comap f P).primeCompl) (Localization.AtPrime P) →
               Function.Surjective ⇑(localRingHom (Ideal.comap f P) P ⋯)) →
           Function.Surjective ⇑(localRingHom (Ideal.comap f P) P ⋯)
   ```

9. `le_sSup_iff_of_directedOn`

   ```lean
   ∀ {α : Type u_2} [inst : CompleteLattice α] (directedOn : Set α → Prop),
     (∀ {s : Set α}, directedOn s → Directed (fun x1 x2 => x1 ≤ x2) Subtype.val) →
       ∀ {s : Set α} {a : α}, s.Nonempty → s.Finite → directedOn s → (a ≤ sSup s ↔ ∃ b ∈ s, a ≤ b)
   ```

10. `ModuleCat.biproductIsoPi_inv_comp_π_apply`

   ```lean
   ∀ {R : Type u} [inst : Ring R] (inv : {X Y : ModuleCat R} → (X ≅ Y) → (Y ⟶ X)) {J : Type} [inst_1 : Finite J]
     (f : J → ModuleCat R),
     (∀ (j : J),
         CategoryTheory.CategoryStruct.comp (inv (ModuleCat.biproductIsoPi f)) (CategoryTheory.Limits.biproduct.π f j) =
           ModuleCat.ofHom (LinearMap.proj j)) →
       ∀ (j : J) (x : (j : J) → ↑(f j)),
         (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.biproduct.π f j))
             ((CategoryTheory.ConcreteCategory.hom (inv (ModuleCat.biproductIsoPi f))) x) =
           x j
   ```

11. `Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_insert`

   ```lean
   ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} [inst_1 : NormedAddCommGroup E]
     [inst_2 : NormedSpace 𝕜 E] (insert : E → Set E → Set E),
     (∀ (x : E) (s : Set E), x ∈ insert x s) →
       (∀ (x : E) (s : Set E), s ⊆ insert x s) →
         ∀ {V W V₁ W₁ : E → E} {s : Set E} {x : E},
           V₁ =ᶠ[nhdsWithin x (insert x s)] V →
             W₁ =ᶠ[nhdsWithin x (insert x s)] W →
               VectorField.lieBracketWithin 𝕜 V₁ W₁ s x = VectorField.lieBracketWithin 𝕜 V W s x
   ```

12. `AlgebraicGeometry.Scheme.Spec_stalkClosedPointTo_fromSpecStalk`

   ```lean
   ∀ (fromSpecStalk : (X : AlgebraicGeometry.Scheme) → (x : ↥X) → AlgebraicGeometry.Spec (X.presheaf.stalk x) ⟶ X),
     (∀ {X : AlgebraicGeometry.Scheme} {U : X.Opens} (hU : AlgebraicGeometry.IsAffineOpen U) {x : ↥X} (hxU : x ∈ U),
         hU.fromSpecStalk hxU = fromSpecStalk X x) →
       ∀ {X : AlgebraicGeometry.Scheme} {R : CommRingCat} [inst : IsLocalRing ↑R] (f : AlgebraicGeometry.Spec R ⟶ X),
         CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Spec.map (AlgebraicGeometry.Scheme.stalkClosedPointTo f))
             (fromSpecStalk X (f (IsLocalRing.closedPoint ↑R))) =
           f
   ```

13. `SSet.N.ext_iff`

   ```lean
   ∀ (A : Type w) (n s : A → Type u) (toS : {X : A} → n X → s X),
     (∀ {X : A} (x y : n X), ¬(x = y) = (toS x = toS y) → False) → ∀ {X : A} (x y : n X), x = y ↔ toS x = toS y
   ```

14. `Algebra.IsEffective.of_section`

   ```lean
   ∀ (A : Type w) {R : Type u_1} [inst : CommSemiring R] {S : Type u_2} [inst_1 : Ring S] [inst_2 : Algebra R S]
     [inst_3 : FunLike A S R] (map : TensorProduct R S S →ₐ[R] TensorProduct R R S),
     AlgHomClass A R S R →
       ∀ (g : A), (∀ (a b : S), map (a ⊗ₜ[R] b) = g a ⊗ₜ[R] (AlgHom.id R S) b) → Algebra.IsEffective R S
   ```

15. `MulAction.isPretransitive_compHom`

   ```lean
   ∀ (A : Type w) {E : Type u_4} [inst : Monoid E] {F : Type u_5} [inst_1 : Monoid F] [inst_2 : FunLike A E F]
     {G : Type u_6} [inst_3 : MulAction F G] [MulAction.IsPretransitive F G] [inst_5 : MulAction E G] {f : A},
     (∀ (x : G) (e : E), e • x = f e • x) → Function.Surjective ⇑f → MulAction.IsPretransitive E G
   ```

16. `OrderIso.isGLB_preimage'`

   ```lean
   ∀ {α : Type u_1} [inst : Preorder α] {β : Type u_2} [inst_1 : Preorder β] (isGLB : Set β → β → Prop) (f : α ≃o β),
     (∀ {s : Set β} {x : α}, IsGLB (⇑f ⁻¹' s) x ↔ isGLB s (f x)) →
       ∀ {s : Set β} {x : β}, IsGLB (⇑f ⁻¹' s) (f.symm x) ↔ isGLB s x
   ```

17. `contractLeft_assoc_coevaluation'`

   ```lean
   ∀ (K : Type u) [inst : Field K]
     (toLinearMap :
       {σ σ' : K →+* K} →
         [inst_1 : RingHomInvPair σ σ'] →
           [inst_2 : RingHomInvPair σ' σ] →
             {M : Type v} →
               {M₂ : Type (max u v)} →
                 [inst_3 : AddCommMonoid M] →
                   [inst_4 : AddCommMonoid M₂] →
                     [inst_5 : Module K M] → [inst_6 : Module K M₂] → (M ≃ₛₗ[σ] M₂) → M →ₛₗ[σ] M₂)
     (V : Type v) [inst_1 : AddCommGroup V] [inst_2 : Module K V] [inst_3 : FiniteDimensional K V],
     (let this := Classical.decEq ↑(Module.Basis.ofVectorSpaceIndex K V);
       ∀ (j : ↑(Module.Basis.ofVectorSpaceIndex K V)),
         (((TensorProduct.mk K K V).compr₂ₛₗ
                 (LinearMap.lTensor V (contractLeft K V) ∘ₗ
                   ↑(TensorProduct.assoc K V (Module.Dual K V) V) ∘ₗ LinearMap.rTensor V (coevaluation K V)))
               1)
             ((Module.Basis.ofVectorSpace K V) j) =
           (((TensorProduct.mk K K V).compr₂ₛₗ (toLinearMap (TensorProduct.rid K V).symm ∘ₗ ↑(TensorProduct.lid K V))) 1)
             ((Module.Basis.ofVectorSpace K V) j)) →
       LinearMap.lTensor V (contractLeft K V) ∘ₗ
           ↑(TensorProduct.assoc K V (Module.Dual K V) V) ∘ₗ LinearMap.rTensor V (coevaluation K V) =
         toLinearMap (TensorProduct.rid K V).symm ∘ₗ ↑(TensorProduct.lid K V)
   ```

18. `AddSemiconjBy.addConj_iff`

   ```lean
   ∀ {G : Type u_3} [inst : AddGroup G] (neg : G → G),
     (∀ (a b : G), a + neg b + b = a) →
       ∀ {a x y b : G}, AddSemiconjBy (b + a + neg b) (b + x + neg b) (b + y + neg b) ↔ AddSemiconjBy a x y
   ```

19. `OrderIso.isLUB_image'`

   ```lean
   ∀ {α : Type u_1} [inst : Preorder α] (isLUB : Set α → α → Prop) {β : Type u_2} [inst_1 : Preorder β] (f : α ≃o β),
     (∀ {s : Set α} {x : β}, IsLUB (⇑f '' s) x ↔ isLUB s (f.symm x)) →
       ∀ {s : Set α} {x : α}, IsLUB (⇑f '' s) (f x) ↔ isLUB s x
   ```

20. `GromovHausdorff.HD_below_aux2`

   ```lean
   ∀ {X : Type u} [inst : MetricSpace X] {Y : Type v} [inst_1 : MetricSpace Y] (inr : Y → X ⊕ Y)
     {f : GromovHausdorff.Cb✝ X Y} (C : ℝ) {y : Y}, BddBelow (Set.range fun x => f (Sum.inl x, inr y) + C)
   ```

21. `Finset.Ici_succ_eq_Ioi_of_not_isMax`

   ```lean
   ∀ {α : Type u_1} [inst : LinearOrder α] [inst_1 : LocallyFiniteOrderTop α] [inst_2 : SuccOrder α] (ici : α → Finset α),
     (∀ (a : α), ↑(ici a) = Set.Ici a) → ∀ {a : α}, ¬IsMax a → ici (Order.succ a) = Finset.Ioi a
   ```

22. `contractLeft_assoc_coevaluation`

   ```lean
   ∀ (A : Type w) [inst : AddCommMonoid A] (K : Type u) [inst_1 : Field K] [inst_2 : Module K A] (coevaluation : K →ₗ[K] A)
     (V : Type v) [inst_3 : AddCommGroup V] [inst_4 : Module K V] [inst_5 : FiniteDimensional K V]
     (assoc :
       TensorProduct K (TensorProduct K (Module.Dual K V) V) (Module.Dual K V) ≃ₗ[K] TensorProduct K (Module.Dual K V) A),
     (let this := Classical.decEq ↑(Module.Basis.ofVectorSpaceIndex K V);
       ∀ (j : ↑(Module.Basis.ofVectorSpaceIndex K V)),
         (((TensorProduct.mk K (Module.Dual K V) K).compr₂ₛₗ
                 (LinearMap.rTensor (Module.Dual K V) (contractLeft K V) ∘ₗ
                   ↑assoc.symm ∘ₗ LinearMap.lTensor (Module.Dual K V) coevaluation))
               ((Module.Basis.ofVectorSpace K V).dualBasis j))
             1 =
           (((TensorProduct.mk K (Module.Dual K V) K).compr₂ₛₗ
                 (↑(TensorProduct.lid K (Module.Dual K V)).symm ∘ₗ ↑(TensorProduct.rid K (Module.Dual K V))))
               ((Module.Basis.ofVectorSpace K V).dualBasis j))
             1) →
       LinearMap.rTensor (Module.Dual K V) (contractLeft K V) ∘ₗ
           ↑assoc.symm ∘ₗ LinearMap.lTensor (Module.Dual K V) coevaluation =
         ↑(TensorProduct.lid K (Module.Dual K V)).symm ∘ₗ ↑(TensorProduct.rid K (Module.Dual K V))
   ```

23. `AlgebraicGeometry.Scheme.fromSpecStalk_app`

   ```lean
   ∀ (toLRSHom' : {X Y : AlgebraicGeometry.Scheme} → X.Hom Y → X.Hom Y.toLocallyRingedSpace)
     (app :
       {X Y : AlgebraicGeometry.Scheme} →
         (f : X ⟶ Y) →
           (U : Y.Opens) →
             Y.presheaf.obj (Opposite.op U) ⟶
               X.presheaf.obj (Opposite.op ((TopologicalSpace.Opens.map (toLRSHom' f).base).obj U))),
     (∀ {X : AlgebraicGeometry.Scheme} {U : X.Opens} {x : ↥X} (hxU : x ∈ U),
         ∀ V ∈ X.affineOpens,
           ∀ (hxV : x ∈ ↑V) (hVU : ↑V ⊆ ↑U),
             (fun x_1 =>
                 app (X.fromSpecStalk x) U =
                   CategoryTheory.CategoryStruct.comp (X.presheaf.germ U x hxU)
                     (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (X.presheaf.stalk x)).inv
                       ((AlgebraicGeometry.Spec (X.presheaf.stalk x)).presheaf.map (CategoryTheory.homOfLE ⋯).op)))
               ⋯) →
       ∀ {X : AlgebraicGeometry.Scheme} {U : X.Opens} {x : ↥X} (hxU : x ∈ U),
         app (X.fromSpecStalk x) U =
           CategoryTheory.CategoryStruct.comp (X.presheaf.germ U x hxU)
             (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (X.presheaf.stalk x)).inv
               ((AlgebraicGeometry.Spec (X.presheaf.stalk x)).presheaf.map (CategoryTheory.homOfLE ⋯).op))
   ```

24. `Ideal.le_of_map_algebraMap_le`

   ```lean
   ∀ (A : Type w) (algebraMap : A) {R : Type u_2} [inst : CommSemiring R] (S : Type u_3) [inst_1 : CommSemiring S]
     [inst_2 : Algebra R S] [inst_3 : FunLike A R S],
     (∀ (M : Submonoid R) [IsLocalization M S] (I : Ideal R) (x : R),
         algebraMap x ∈ Ideal.map algebraMap I ↔ ∃ m ∈ M, m * x ∈ I) →
       ∀ (x : R) [IsLocalization.Away x S] {I J : Ideal R},
         Ideal.map algebraMap I ≤ Ideal.map algebraMap J → (∀ (y : R), x * y ∈ J → y ∈ J) → I ≤ J
   ```

25. `Algebra.TensorProduct.includeLeftSubRight_zero_of_mem_range`

   ```lean
   ∀ {R : Type u_1} [inst : CommSemiring R] {S : Type u_2} [inst_1 : Ring S] [inst_2 : Algebra R S]
     (algebraMap : {inst : CommSemiring R} → {inst_3 : Semiring S} → [self : Algebra R S] → R →+* S),
     (∀ (r : R), algebraMap r = r • 1) →
       ∀ {s : S}, s ∈ Set.range ⇑algebraMap → (Algebra.TensorProduct.includeLeftSubRight R S) s = 0
   ```

26. `Algebra.IsEffective.eqLocus_includeLeft_includeRight`

   ```lean
   ∀ {R : Type u_1} [inst : CommSemiring R] {S : Type u_2} [inst_1 : Ring S] [inst_2 : Algebra R S]
     (coe : Subring S → Set S),
     (∀ s ∈ coe (Algebra.TensorProduct.includeLeftRingHom.eqLocus Algebra.TensorProduct.includeRight.toRingHom),
         s ⊗ₜ[R] 1 = 1 ⊗ₜ[R] s) →
       (∀ {p : Subring S} {x : S}, x ∈ coe p ↔ x ∈ p) →
         Algebra.IsEffective R S →
           coe (Algebra.TensorProduct.includeLeftRingHom.eqLocus Algebra.TensorProduct.includeRight.toRingHom) =
             Set.range ⇑(algebraMap R S)
   ```

27. `Algebra.IsEffective.eqLocus_includeLeft_includeRight`

   ```lean
   ∀ (A : Type u_2) [inst : Ring A] {R : Type u_1} [inst_1 : CommSemiring R] [inst_2 : Algebra R A] [inst_3 : Module R A]
     {S : Type u_2} [inst_4 : Ring S] [inst_5 : Algebra R S] (includeLeftRingHom : S →+* A) (includeRight : S →ₐ[R] A)
     (includeLeftSubRight : S →ₗ[R] A) (tmul : S → S → A),
     (Algebra.IsEffective R S → ∀ (s : S), includeLeftSubRight s = 0 ↔ s ∈ Set.range ⇑(Algebra.linearMap R S)) →
       (∀ s ∈ ↑(includeLeftRingHom.eqLocus includeRight.toRingHom), tmul s 1 = tmul 1 s) →
         (∀ (s : S), includeLeftSubRight s = tmul s 1 - tmul 1 s) →
           (∀ (s : S) (w : R) (hr : (algebraMap R S) w = s),
               (fun x => s ∈ ↑(includeLeftRingHom.eqLocus includeRight.toRingHom)) ⋯) →
             Algebra.IsEffective R S → ↑(includeLeftRingHom.eqLocus includeRight.toRingHom) = Set.range ⇑(algebraMap R S)
   ```

28. `contractLeft_assoc_coevaluation'`

   ```lean
   ∀ (K : Type u) [inst : Field K] (V : Type v) [inst_1 : AddCommGroup V] [inst_2 : Module K V]
     [inst_3 : FiniteDimensional K V] (contractLeft : TensorProduct K (Module.Dual K V) V →ₗ[K] K),
     (let this := Classical.decEq ↑(Module.Basis.ofVectorSpaceIndex K V);
       ∀ (j : ↑(Module.Basis.ofVectorSpaceIndex K V)),
         (((TensorProduct.mk K K V).compr₂ₛₗ
                 (LinearMap.lTensor V contractLeft ∘ₗ
                   ↑(TensorProduct.assoc K V (Module.Dual K V) V) ∘ₗ LinearMap.rTensor V (coevaluation K V)))
               1)
             ((Module.Basis.ofVectorSpace K V) j) =
           (((TensorProduct.mk K K V).compr₂ₛₗ (↑(TensorProduct.rid K V).symm ∘ₗ ↑(TensorProduct.lid K V))) 1)
             ((Module.Basis.ofVectorSpace K V) j)) →
       LinearMap.lTensor V contractLeft ∘ₗ
           ↑(TensorProduct.assoc K V (Module.Dual K V) V) ∘ₗ LinearMap.rTensor V (coevaluation K V) =
         ↑(TensorProduct.rid K V).symm ∘ₗ ↑(TensorProduct.lid K V)
   ```

29. `VectorField.lieBracketWithin_of_mem_nhdsWithin`

   ```lean
   ∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} [inst_1 : NormedAddCommGroup E]
     [inst_2 : NormedSpace 𝕜 E] (uniqueDiffWithinAt : Set E → E → Prop) {V : E → E},
     (∀ {x : E} {s t : Set E},
         t ∈ nhdsWithin x s →
           uniqueDiffWithinAt s x → DifferentiableWithinAt 𝕜 V t x → fderivWithin 𝕜 V s x = fderivWithin 𝕜 V t x) →
       ∀ {W : E → E},
         (∀ {x : E} {s t : Set E},
             t ∈ nhdsWithin x s →
               uniqueDiffWithinAt s x → DifferentiableWithinAt 𝕜 W t x → fderivWithin 𝕜 W s x = fderivWithin 𝕜 W t x) →
           ∀ {s t : Set E} {x : E},
             t ∈ nhdsWithin x s →
               uniqueDiffWithinAt s x →
                 DifferentiableWithinAt 𝕜 V t x →
                   DifferentiableWithinAt 𝕜 W t x →
                     VectorField.lieBracketWithin 𝕜 V W s x = VectorField.lieBracketWithin 𝕜 V W t x
   ```

30. `Algebra.IsEffective.eqLocus_includeLeft_includeRight`

   ```lean
   ∀ {R : Type u_1} [inst : CommSemiring R] {S : Type u_2} [inst_1 : Ring S] [inst_2 : Algebra R S]
     (toRingHom : (S →ₐ[R] TensorProduct R S S) → S →+* TensorProduct R S S),
     (∀ s ∈ ↑(Algebra.TensorProduct.includeLeftRingHom.eqLocus (toRingHom Algebra.TensorProduct.includeRight)),
         s ⊗ₜ[R] 1 = 1 ⊗ₜ[R] s) →
       (∀ (s : S) (w : R) (hr : (algebraMap R S) w = s),
           (fun x =>
               s ∈ ↑(Algebra.TensorProduct.includeLeftRingHom.eqLocus (toRingHom Algebra.TensorProduct.includeRight)))
             ⋯) →
         Algebra.IsEffective R S →
           ↑(Algebra.TensorProduct.includeLeftRingHom.eqLocus (toRingHom Algebra.TensorProduct.includeRight)) =
             Set.range ⇑(algebraMap R S)
   ```
