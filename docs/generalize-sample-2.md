# The 30 lemma results read for the second bar

Picked at random from the 138 `general` results of the run on `--sample 2 24` ([generalize.md](generalize.md)), and
marked by Claude. **Worth stating: 23 of 30.** Number 13 has no new hypothesis, so the letter of the bar would
count it too. The closest calls among the yeses are 9, 17, 22 and 28, where the hypothesis nearly fixes what the variable is.

| | Theorem | Replaced | Worth stating | The new hypotheses |
|---|---|---|---|---|
| 1 | `AlgebraicGeometry.Scheme.le_ord_iff` | `AlgebraicGeometry.Scheme.toLocallyRingedSpace` | no | about `ord` and four other new variables, not the replaced constant |
| 2 | `AlgebraicGeometry.Scheme.le_ord_iff` | `WithZero.coe` | yes | `a ≤ unzero y ↔ coe a ≤ y` |
| 3 | `AlgebraicGeometry.Scheme.le_ord_iff` | `Multiplicative.ofAdd` | yes | `toAdd (ofAdd x) = x` |
| 4 | `Module.finite_of_rank_eq_nat` | `Module.rank R M` | yes | independent families have at most `rank` members |
| 5 | `CategoryTheory.ShrinkHoms.isGrothendieckAbelian` | `CategoryTheory.ShrinkHoms.{u} C` | yes | no hypothesis: any abelian category equivalent to a Grothendieck abelian one |
| 6 | `IsIntegrallyClosed.of_localization` | `PrimeSpectrum R` | yes | any family of prime ideals |
| 7 | `HomologicalComplex.mapBifunctorMapHomotopy.comm₁_aux` | `@HomologicalComplex.Hom.f I₂ C₂ inst✝¹⁰` | no | commutes with `d`, but also a formula for another constant, `hom₁` |
| 8 | `FirstOrder.Ring.realize_neg` | `@FirstOrder.Language.Term.realize` | yes | `realize (f t) = f (realize t)` |
| 9 | `AlgebraicGeometry.Scheme.le_ord_iff` | `@AlgebraicGeometry.Scheme.ordHom` | yes | how `ord` is read off from `ordHom` |
| 10 | `CategoryTheory.Bicategory.InducedBicategory.Hom.ext_iff` | `Quiver.Hom` | yes | any injective function on the morphisms |
| 11 | `MvPolynomial.totalDegree_mul_of_isDomain` | `HAdd.hAdd` | yes | cancellation, and the degree of `x + y` |
| 12 | `LinearMap.IsWeak.coeFn_continuous` | `LinearMap` | yes | no hypothesis: any type of maps |
| 13 | `CochainComplex.homotopyUnop_hom_eq` | `CochainComplex.homotopyUnop_hom_eq._auto_1` | no | replaces the text of a default tactic, which says nothing; no hypothesis, so counted by the letter of the bar |
| 14 | `MvPolynomial.degreeOf_pow_eq` | `HPow.hPow` | yes | `pow b n` is the product of `n` copies of `b` |
| 15 | `iSupIndep.subtype_ne_bot_le_finrank` | `ℕ` | no | one of three is a step of the proof, and nearly the theorem |
| 16 | `exists_covBy_seq_of_wellFoundedLT_wellFoundedGT` | `LT.lt` | yes | any well-founded relation on `ℕ` |
| 17 | `HomologicalComplex.mapBifunctorMapHomotopy.comm₁_aux` | `@HomologicalComplex.mapBifunctorMapHomotopy.hom₁ C₁ C₂ D` | yes | what `hom₁` is on each summand |
| 18 | `CochainComplex.exactAt_op` | `@HomologicalComplex.ExactAt C inst✝¹ CategoryTheory.Preadditive.preadditiveHasZeroMorphisms` | yes | exactness at `j` is exactness of the short complex there |
| 19 | `HomologicalComplex.mapBifunctorMapHomotopy.comm₁_aux` | `CategoryTheory.Functor.map` | no | a formula for another constant, `hom₁` |
| 20 | `FirstOrder.Ring.realize_zero` | `@FirstOrder.Language.Term.realize` | yes | `realize` of a constant symbol |
| 21 | `iSupIndep.subtype_ne_bot_le_finrank` | `Fintype.card { i //` | yes | `card` is the cardinality |
| 22 | `AlgebraicGeometry.Scheme.ord_algebraMap_section_nonneg` | `↑(X.presheaf.obj (Opposite.op U)) →+*` | yes | the map factors through the stalk |
| 23 | `Nat.eleven_dvd_of_palindrome` | `List.Palindrome` | yes | the property gives a palindrome after a cast |
| 24 | `AbsoluteValue.exists_partition_int` | `HSub.hSub` | yes | `↑(sub m n) = ↑m - ↑n` |
| 25 | `MvPolynomial.totalDegree_mul_of_isDomain` | `HMul.hMul` | no | the theorem for `degree` instead of `totalDegree` |
| 26 | `AbsoluteValue.exists_partition_int` | `HSMul.hSMul` | yes | `smul r x = ↑r * x` |
| 27 | `CategoryTheory.Types.isCardinalPresentable_iff` | `HasCardinalLT X` | no | one direction of the theorem |
| 28 | `HomologicalComplex.mapBifunctorMapHomotopy.comm₁` | `@HomologicalComplex.mapBifunctorMap C₁ C₂ D` | yes | what the map is on each summand |
| 29 | `exists_finset_linearIndependent_of_le_finrank` | `LE.le` | yes | `a ≤ 0 ↔ a = 0`, transitivity with `=`, and casts |
| 30 | `CochainComplex.exactAt_op` | `@HomologicalComplex.ExactAt Cᵒᵖ CategoryTheory.Category.opposite CategoryTheory.Limits.hasZeroMorphismsOpposite` | yes | exactness at `j` is exactness of the short complex there |

## The statements

1. `AlgebraicGeometry.Scheme.le_ord_iff`

   ```lean
   ∀ (toLocallyRingedSpace : AlgebraicGeometry.Scheme → AlgebraicGeometry.LocallyRingedSpace)
     [inst : {X : AlgebraicGeometry.Scheme} → Preorder ↑↑(toLocallyRingedSpace X).toPresheafedSpace]
     (functionField :
       (X : AlgebraicGeometry.Scheme) → [IrreducibleSpace ↑↑(toLocallyRingedSpace X).toPresheafedSpace] → CommRingCat)
     (h_irreducibleSpace_of_isIntegral :
       ∀ (X : AlgebraicGeometry.Scheme) [AlgebraicGeometry.IsIntegral X],
         IrreducibleSpace ↑↑(toLocallyRingedSpace X).toPresheafedSpace)
     [inst_1 : (X : AlgebraicGeometry.Scheme) → [inst : AlgebraicGeometry.IsIntegral X] → Field ↑(functionField X)]
     (ord :
       {X : AlgebraicGeometry.Scheme} →
         [inst : AlgebraicGeometry.IsIntegral X] →
           [AlgebraicGeometry.IsLocallyNoetherian X] →
             ↑(functionField X) → ↑↑(toLocallyRingedSpace X).toPresheafedSpace → ℤ)
     (ordHom :
       {X : AlgebraicGeometry.Scheme} →
         [inst_2 : AlgebraicGeometry.IsIntegral X] →
           [AlgebraicGeometry.IsLocallyNoetherian X] →
             (z : ↑↑(toLocallyRingedSpace X).toPresheafedSpace) →
               Order.coheight z = 1 → ↑(functionField X) →*₀ WithZero (Multiplicative ℤ)),
     (∀ {X : AlgebraicGeometry.Scheme} [inst_2 : AlgebraicGeometry.IsIntegral X]
         [inst_3 : AlgebraicGeometry.IsLocallyNoetherian X] {x : ↑↑(toLocallyRingedSpace X).toPresheafedSpace}
         (hx : Order.coheight x = 1) {f : ↑(functionField X)} (hf : f ≠ 0),
         ord f x = Multiplicative.toAdd (WithZero.unzero ⋯)) →
       ∀ {X : AlgebraicGeometry.Scheme} [inst_2 : AlgebraicGeometry.IsIntegral X]
         [inst_3 : AlgebraicGeometry.IsLocallyNoetherian X] {x : ↑↑(toLocallyRingedSpace X).toPresheafedSpace}
         (hx : Order.coheight x = 1) {f : ↑(functionField X)},
         f ≠ 0 → ∀ {n : ℤ}, n ≤ ord f x ↔ ↑(Multiplicative.ofAdd n) ≤ (ordHom x hx) f
   ```

2. `AlgebraicGeometry.Scheme.le_ord_iff`

   ```lean
   ∀ (coe : Multiplicative ℤ → WithZero (Multiplicative ℤ)),
     (∀ {y : WithZero (Multiplicative ℤ)} {a : Multiplicative ℤ} (hy : y ≠ 0), a ≤ WithZero.unzero hy ↔ coe a ≤ y) →
       ∀ {X : AlgebraicGeometry.Scheme} [inst : AlgebraicGeometry.IsIntegral X]
         [inst_1 : AlgebraicGeometry.IsLocallyNoetherian X] {x : ↥X} (hx : Order.coheight x = 1) {f : ↑X.functionField},
         f ≠ 0 →
           ∀ {n : ℤ},
             n ≤ AlgebraicGeometry.Scheme.ord f x ↔ coe (Multiplicative.ofAdd n) ≤ (AlgebraicGeometry.Scheme.ordHom x hx) f
   ```

3. `AlgebraicGeometry.Scheme.le_ord_iff`

   ```lean
   ∀ (ofAdd : ℤ ≃ Multiplicative ℤ),
     (∀ (x : ℤ), Multiplicative.toAdd (ofAdd x) = x) →
       ∀ {X : AlgebraicGeometry.Scheme} [inst : AlgebraicGeometry.IsIntegral X]
         [inst_1 : AlgebraicGeometry.IsLocallyNoetherian X] {x : ↥X} (hx : Order.coheight x = 1) {f : ↑X.functionField},
         f ≠ 0 → ∀ {n : ℤ}, n ≤ AlgebraicGeometry.Scheme.ord f x ↔ ↑(ofAdd n) ≤ (AlgebraicGeometry.Scheme.ordHom x hx) f
   ```

4. `Module.finite_of_rank_eq_nat`

   ```lean
   ∀ (rank : Cardinal.{v}) {R : Type u} [inst : Semiring R] {M : Type v} [inst_1 : AddCommMonoid M] [inst_2 : Module R M]
     [Module.Free R M],
     (∀ [Nontrivial R] {ι : Type v} {v : ι → M}, LinearIndependent R v → Cardinal.mk ι ≤ rank) →
       ∀ {n : ℕ}, rank = ↑n → Module.Finite R M
   ```

5. `CategoryTheory.ShrinkHoms.isGrothendieckAbelian`

   ```lean
   ∀ (A : Type u) [inst : CategoryTheory.Category.{w, u} A] [inst_1 : CategoryTheory.Abelian A] (C : Type u)
     [inst_2 : CategoryTheory.Category.{v, u} C] [inst_3 : CategoryTheory.Abelian C]
     [CategoryTheory.IsGrothendieckAbelian.{w, v, u} C] (equivalence : C ≌ A),
     CategoryTheory.IsGrothendieckAbelian.{w, w, u} A
   ```

6. `IsIntegrallyClosed.of_localization`

   ```lean
   ∀ (A : Type w) {R : Type u_1} [inst : CommRing R] [inst_1 : IsDomain R] (asIdeal : A → Ideal R)
     (h_isPrime : ∀ (self : A), (asIdeal self).IsPrime) (S : Set A),
     (∀ p ∈ S, IsIntegrallyClosed (Localization.AtPrime (asIdeal p))) →
       ⨅ p ∈ S, Localization.subalgebra (FractionRing R) (asIdeal p).primeCompl ⋯ = ⊥ → IsIntegrallyClosed R
   ```

7. `HomologicalComplex.mapBifunctorMapHomotopy.comm₁_aux`

   ```lean
   ∀ {C₁ : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C₁] [inst_1 : CategoryTheory.Preadditive C₁]
     {C₂ : Type u_2} [inst_2 : CategoryTheory.Category.{v_2, u_2} C₂] [inst_3 : CategoryTheory.Preadditive C₂]
     {D : Type u_3} [inst_4 : CategoryTheory.Category.{v_3, u_3} D] [inst_5 : CategoryTheory.Preadditive D] {I₁ : Type u_4}
     {I₂ : Type u_5} (f : {c : ComplexShape I₂} → {A B : HomologicalComplex C₂ c} → A.Hom B → (i : I₂) → A.X i ⟶ B.X i),
     (∀ {c : ComplexShape I₂} {A B : HomologicalComplex C₂ c} (f_1 : A.Hom B) (i j : I₂),
         CategoryTheory.CategoryStruct.comp (f f_1 i) (B.d i j) = CategoryTheory.CategoryStruct.comp (A.d i j) (f f_1 j)) →
       ∀ {J : Type u_6} [inst_6 : DecidableEq J],
         (∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
             (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
             (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
             [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
             [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] (i₁ i₁' : I₁) (i₂ : I₂) (j j' : J)
             (h : c₁.π c₂ c (i₁', i₂) = j),
             c₁.prev i₁' = i₁ →
               CategoryTheory.CategoryStruct.comp (K₁.ιMapBifunctor K₂ F c i₁' i₂ j h)
                   (HomologicalComplex.mapBifunctorMapHomotopy.hom₁ h₁ f₂ F c j j') =
                 c₁.ε₁ c₂ c (i₁, i₂) •
                   CategoryTheory.CategoryStruct.comp ((F.map (h₁.hom i₁' i₁)).app (K₂.X i₂))
                     (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f f₂ i₂))
                       (L₁.ιMapBifunctorOrZero L₂ F c i₁ i₂ j'))) →
           ∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
             (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
             (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
             [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
             [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] {i₁ i₁' : I₁},
             c₁.Rel i₁ i₁' →
               ∀ {i₂ i₂' : I₂},
                 c₂.Rel i₂ i₂' →
                   ∀ (j : J),
                     c₁.π c₂ c (i₁', i₂) = j →
                       c₁.ε₁ c₂ c (i₁, i₂) •
                           CategoryTheory.CategoryStruct.comp ((F.map (h₁.hom i₁' i₁)).app (K₂.X i₂))
                             (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f f₂ i₂))
                               ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj L₁).obj L₂).d₂ c i₁ i₂ j)) =
                         -CategoryTheory.CategoryStruct.comp
                             ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).d₂ c i₁' i₂ (c.next j))
                             (HomologicalComplex.mapBifunctorMapHomotopy.hom₁ h₁ f₂ F c (c.next j) j)
   ```

8. `FirstOrder.Ring.realize_neg`

   ```lean
   ∀ (realize : {L : FirstOrder.Language} → {M : Type u_2} → [L.Structure M] → {α : Type u_1} → (α → M) → L.Term α → M)
     {α : Type u_1} {R : Type u_2} [inst : Add R] [inst_1 : Mul R] [inst_2 : Neg R] [inst_3 : One R] [inst_4 : Zero R]
     [inst_5 : FirstOrder.Ring.CompatibleRing R] (x : FirstOrder.Language.ring.Term α) (v : α → R),
     (∀ {L : FirstOrder.Language} [inst : L.Structure R] {f : L.Functions 1} {t : L.Term α},
         realize v (f.apply₁ t) = FirstOrder.Language.Structure.funMap f ![realize v t]) →
       realize v (-x) = -realize v x
   ```

9. `AlgebraicGeometry.Scheme.le_ord_iff`

   ```lean
   ∀
     (ordHom :
       {X : AlgebraicGeometry.Scheme} →
         [inst : AlgebraicGeometry.IsIntegral X] →
           [AlgebraicGeometry.IsLocallyNoetherian X] →
             (z : ↥X) → Order.coheight z = 1 → ↑X.functionField →*₀ WithZero (Multiplicative ℤ)),
     (∀ {X : AlgebraicGeometry.Scheme} [inst : AlgebraicGeometry.IsIntegral X]
         [inst_1 : AlgebraicGeometry.IsLocallyNoetherian X] {x : ↥X} (hx : Order.coheight x = 1) {f : ↑X.functionField}
         (hf : f ≠ 0), AlgebraicGeometry.Scheme.ord f x = Multiplicative.toAdd (WithZero.unzero ⋯)) →
       ∀ {X : AlgebraicGeometry.Scheme} [inst : AlgebraicGeometry.IsIntegral X]
         [inst_1 : AlgebraicGeometry.IsLocallyNoetherian X] {x : ↥X} (hx : Order.coheight x = 1) {f : ↑X.functionField},
         f ≠ 0 → ∀ {n : ℤ}, n ≤ AlgebraicGeometry.Scheme.ord f x ↔ ↑(Multiplicative.ofAdd n) ≤ (ordHom x hx) f
   ```

10. `CategoryTheory.Bicategory.InducedBicategory.Hom.ext_iff`

   ```lean
   ∀ {B : Type u_1} {C : Type u_2} (hom : C → C → Type u_4) {inst : CategoryTheory.Bicategory C} {F : B → C}
     (hom2 : {X Y : CategoryTheory.Bicategory.InducedBicategory C F} → X.Hom Y → hom (F X) (F Y)),
     (∀ {X Y : CategoryTheory.Bicategory.InducedBicategory C F} {x y : X.Hom Y}, hom2 x = hom2 y → x = y) →
       ∀ {X Y : CategoryTheory.Bicategory.InducedBicategory C F} {x y : X.Hom Y}, x = y ↔ hom2 x = hom2 y
   ```

11. `MvPolynomial.totalDegree_mul_of_isDomain`

   ```lean
   ∀ (add : ℕ → ℕ → ℕ),
     (∀ {m k n : ℕ}, add n m = add n k ↔ m = k) →
       ∀ {R : Type u_1} [inst : CommSemiring R] [NoZeroDivisors R] {σ : Type u_2},
         (∀ (x y : σ →₀ ℕ), Finsupp.degree (x + y) = add (Finsupp.degree x) (Finsupp.degree y)) →
           ∀ {f g : MvPolynomial σ R}, f ≠ 0 → g ≠ 0 → (f * g).totalDegree = add f.totalDegree g.totalDegree
   ```

12. `LinearMap.IsWeak.coeFn_continuous`

   ```lean
   ∀ {𝕜 : Type u_2} [inst : CommSemiring 𝕜] [inst_1 : TopologicalSpace 𝕜]
     (linearMap :
       (𝕜 →+* 𝕜) →
         (M : Type u_3) →
           (M₂ : Type (max u_2 u_4)) →
             [inst_2 : AddCommMonoid M] →
               [inst_3 : AddCommMonoid M₂] → [Module 𝕜 M] → [Module 𝕜 M₂] → Type (max u_3 u_2 u_4))
     {E : Type u_3} [inst_2 : AddCommMonoid E] [inst_3 : Module 𝕜 E] [inst_4 : TopologicalSpace E] {F : Type u_4}
     [inst_5 : AddCommMonoid F] [inst_6 : Module 𝕜 F]
     [inst_7 : FunLike (linearMap (RingHom.id 𝕜) E (F →ₗ[𝕜] 𝕜)) E (F →ₗ[𝕜] 𝕜)]
     (B : linearMap (RingHom.id 𝕜) E (F →ₗ[𝕜] 𝕜)),
     inst_4 = TopologicalSpace.induced (fun x1 x2 => (B x1) x2) Pi.topologicalSpace → Continuous fun x1 x2 => (B x1) x2
   ```

13. `CochainComplex.homotopyUnop_hom_eq`

   ```lean
   ∀ (step : Lean.Syntax) {C : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C]
     [inst_1 : CategoryTheory.Preadditive C] {K L : CochainComplex C ℤ} {f g : K ⟶ L}
     (h : Homotopy ((CochainComplex.opEquivalence C).functor.map f.op) ((CochainComplex.opEquivalence C).functor.map g.op))
     (p q p' q' : ℤ) (hp : autoParam (p + p' = 0) step)
     (hq : autoParam (q + q' = 0) CochainComplex.homotopyUnop_hom_eq._auto_3),
     (CochainComplex.homotopyUnop h).hom p q =
       CategoryTheory.CategoryStruct.comp (HomologicalComplex.XIsoOfEq K ⋯).hom
         (CategoryTheory.CategoryStruct.comp (h.hom q' p').unop (HomologicalComplex.XIsoOfEq L ⋯).hom)
   ```

14. `MvPolynomial.degreeOf_pow_eq`

   ```lean
   ∀ {R : Type u_1} [inst : CommSemiring R] [NoZeroDivisors R] {σ : Type u_2}
     (pow : MvPolynomial σ R → ℕ → MvPolynomial σ R),
     (∀ (b : MvPolynomial σ R) (n : ℕ), pow b n = ∏ _k ∈ Finset.range n, b) →
       ∀ (i : σ) (p : MvPolynomial σ R) (n : ℕ), p ≠ 0 → MvPolynomial.degreeOf i (pow p n) = n * MvPolynomial.degreeOf i p
   ```

15. `iSupIndep.subtype_ne_bot_le_finrank`

   ```lean
   ∀ (A : Type w_1) [inst : PartialOrder A] (card finrank : A) (cast : A → Cardinal.{w}),
     (∀ {m n : A}, cast m ≤ cast n ↔ m ≤ n) →
       ∀ {ι : Type w} {R : Type u} [inst_1 : Ring R] {M : Type v} [inst_2 : AddCommGroup M] [inst_3 : Module R M]
         {p : ι → Submodule R M},
         Cardinal.mk { i // ¬p i = ⊥ } = cast card →
           (iSupIndep p → Cardinal.mk { i // p i ≠ ⊥ } ≤ cast finrank) → iSupIndep p → card ≤ finrank
   ```

16. `exists_covBy_seq_of_wellFoundedLT_wellFoundedGT`

   ```lean
   ∀ (lt : ℕ → ℕ → Prop),
     (WellFounded fun x1 x2 => lt x1 x2) →
       ∀ (α : Type u_3) [inst : Preorder α] [Nonempty α] [wfl : WellFoundedLT α] [wfg : WellFoundedGT α],
         ∃ a, IsMin (a 0) ∧ ∃ n, IsMax (a n) ∧ ∀ (i : ℕ), lt i n → a i ⋖ a (i + 1)
   ```

17. `HomologicalComplex.mapBifunctorMapHomotopy.comm₁_aux`

   ```lean
   ∀ {C₁ : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C₁] [inst_1 : CategoryTheory.Preadditive C₁]
     {C₂ : Type u_2} [inst_2 : CategoryTheory.Category.{v_2, u_2} C₂] [inst_3 : CategoryTheory.Preadditive C₂]
     {D : Type u_3} [inst_4 : CategoryTheory.Category.{v_3, u_3} D] [inst_5 : CategoryTheory.Preadditive D] {I₁ : Type u_4}
     {I₂ : Type u_5} {J : Type u_6} [inst_6 : DecidableEq J]
     (hom₁ :
       {c₁ : ComplexShape I₁} →
         {c₂ : ComplexShape I₂} →
           {K₁ L₁ : HomologicalComplex C₁ c₁} →
             {f₁ f₁' : K₁ ⟶ L₁} →
               Homotopy f₁ f₁' →
                 {K₂ L₂ : HomologicalComplex C₂ c₂} →
                   (K₂ ⟶ L₂) →
                     (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) →
                       [inst_7 : F.Additive] →
                         [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] →
                           (c : ComplexShape J) →
                             [inst_9 : DecidableEq J] →
                               [inst_10 : TotalComplexShape c₁ c₂ c] →
                                 [inst_11 : K₁.HasMapBifunctor K₂ F c] →
                                   [inst_12 : L₁.HasMapBifunctor L₂ F c] →
                                     (j j' : J) → (K₁.mapBifunctor K₂ F c).X j ⟶ (L₁.mapBifunctor L₂ F c).X j'),
     (∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
         (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
         (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
         [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
         [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] (i₁ i₁' : I₁) (i₂ : I₂) (j j' : J)
         (h : c₁.π c₂ c (i₁', i₂) = j),
         c₁.prev i₁' = i₁ →
           CategoryTheory.CategoryStruct.comp (K₁.ιMapBifunctor K₂ F c i₁' i₂ j h) (hom₁ h₁ f₂ F c j j') =
             c₁.ε₁ c₂ c (i₁, i₂) •
               CategoryTheory.CategoryStruct.comp ((F.map (h₁.hom i₁' i₁)).app (K₂.X i₂))
                 (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f₂.f i₂))
                   (L₁.ιMapBifunctorOrZero L₂ F c i₁ i₂ j'))) →
       ∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
         (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
         (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
         [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
         [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] {i₁ i₁' : I₁},
         c₁.Rel i₁ i₁' →
           ∀ {i₂ i₂' : I₂},
             c₂.Rel i₂ i₂' →
               ∀ (j : J),
                 c₁.π c₂ c (i₁', i₂) = j →
                   c₁.ε₁ c₂ c (i₁, i₂) •
                       CategoryTheory.CategoryStruct.comp ((F.map (h₁.hom i₁' i₁)).app (K₂.X i₂))
                         (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f₂.f i₂))
                           ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj L₁).obj L₂).d₂ c i₁ i₂ j)) =
                     -CategoryTheory.CategoryStruct.comp
                         ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).d₂ c i₁' i₂ (c.next j))
                         (hom₁ h₁ f₂ F c (c.next j) j)
   ```

18. `CochainComplex.exactAt_op`

   ```lean
   ∀ {C : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C] [inst_1 : CategoryTheory.Preadditive C]
     (exactAt : {c : ComplexShape ℤ} → HomologicalComplex C c → ℤ → Prop),
     (∀ {c : ComplexShape ℤ} (K : HomologicalComplex C c) (i j k : ℤ),
         c.prev j = i → c.next j = k → (exactAt K j ↔ (K.sc' i j k).Exact)) →
       ∀ {K : CochainComplex C ℤ} {n : ℤ},
         exactAt K n →
           ∀ (m : ℤ),
             autoParam (n + m = 0) CochainComplex.exactAt_op._auto_1 →
               HomologicalComplex.ExactAt ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K)) m
   ```

19. `HomologicalComplex.mapBifunctorMapHomotopy.comm₁_aux`

   ```lean
   ∀ {C₁ : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C₁] [inst_1 : CategoryTheory.Preadditive C₁]
     {C₂ : Type u_2} [inst_2 : CategoryTheory.Category.{v_2, u_2} C₂] [inst_3 : CategoryTheory.Preadditive C₂]
     {D : Type u_3} [inst_4 : CategoryTheory.Category.{v_3, u_3} D] [inst_5 : CategoryTheory.Preadditive D]
     (map :
       (self : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) → {X Y : C₁} → (X ⟶ Y) → (self.obj X ⟶ self.obj Y))
     {I₁ : Type u_4} {I₂ : Type u_5} {J : Type u_6} [inst_6 : DecidableEq J],
     (∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
         (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
         (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
         [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
         [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] (i₁ i₁' : I₁) (i₂ : I₂) (j j' : J)
         (h : c₁.π c₂ c (i₁', i₂) = j),
         c₁.prev i₁' = i₁ →
           CategoryTheory.CategoryStruct.comp (K₁.ιMapBifunctor K₂ F c i₁' i₂ j h)
               (HomologicalComplex.mapBifunctorMapHomotopy.hom₁ h₁ f₂ F c j j') =
             c₁.ε₁ c₂ c (i₁, i₂) •
               CategoryTheory.CategoryStruct.comp ((map F (h₁.hom i₁' i₁)).app (K₂.X i₂))
                 (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f₂.f i₂))
                   (L₁.ιMapBifunctorOrZero L₂ F c i₁ i₂ j'))) →
       ∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
         (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
         (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
         [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
         [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] {i₁ i₁' : I₁},
         c₁.Rel i₁ i₁' →
           ∀ {i₂ i₂' : I₂},
             c₂.Rel i₂ i₂' →
               ∀ (j : J),
                 c₁.π c₂ c (i₁', i₂) = j →
                   c₁.ε₁ c₂ c (i₁, i₂) •
                       CategoryTheory.CategoryStruct.comp ((map F (h₁.hom i₁' i₁)).app (K₂.X i₂))
                         (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f₂.f i₂))
                           ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj L₁).obj L₂).d₂ c i₁ i₂ j)) =
                     -CategoryTheory.CategoryStruct.comp
                         ((((F.mapBifunctorHomologicalComplex c₁ c₂).obj K₁).obj K₂).d₂ c i₁' i₂ (c.next j))
                         (HomologicalComplex.mapBifunctorMapHomotopy.hom₁ h₁ f₂ F c (c.next j) j)
   ```

20. `FirstOrder.Ring.realize_zero`

   ```lean
   ∀ (realize : {L : FirstOrder.Language} → {M : Type u_2} → [L.Structure M] → {α : Type u_1} → (α → M) → L.Term α → M)
     {α : Type u_1} {R : Type u_2} [inst : Add R] [inst_1 : Mul R] [inst_2 : Neg R] [inst_3 : One R] [inst_4 : Zero R]
     [inst_5 : FirstOrder.Ring.CompatibleRing R] (v : α → R),
     (∀ {L : FirstOrder.Language} [inst : L.Structure R] {c : L.Constants}, realize v c.term = ↑c) → realize v 0 = 0
   ```

21. `iSupIndep.subtype_ne_bot_le_finrank`

   ```lean
   ∀ (card : ℕ) {ι : Type w} {R : Type u} [inst : Ring R] [IsDomain R] [StrongRankCondition R] {M : Type v}
     [inst_3 : AddCommGroup M] [inst_4 : Module R M] [Module.IsTorsionFree R M] [Module.Finite R M]
     {p : ι → Submodule R M}, Cardinal.mk { i // ¬p i = ⊥ } = ↑card → iSupIndep p → card ≤ Module.finrank R M
   ```

22. `AlgebraicGeometry.Scheme.ord_algebraMap_section_nonneg`

   ```lean
   ∀ (A : Type u) (algebraMap : A) {X : AlgebraicGeometry.Scheme} [inst : AlgebraicGeometry.IsIntegral X]
     [inst_1 : AlgebraicGeometry.IsLocallyNoetherian X] {U : X.Opens}
     [inst_2 : FunLike A ↑(X.presheaf.obj (Opposite.op U)) ↑X.functionField] (w : ↥U),
     (∀ (x : ↑(X.presheaf.obj (Opposite.op U))),
         algebraMap x =
           (Algebra.algebraMap ↑(X.presheaf.stalk ↑w) ↑X.functionField)
             ((Algebra.algebraMap ↑(X.presheaf.obj (Opposite.op U)) ↑(X.presheaf.stalk ↑w)) x)) →
       ∀ {r : ↑(X.presheaf.obj (Opposite.op U))}, r ≠ 0 → 0 ≤ AlgebraicGeometry.Scheme.ord (algebraMap r) ↑w
   ```

23. `Nat.eleven_dvd_of_palindrome`

   ```lean
   ∀ (palindrome : List ℕ → Prop),
     (∀ {l : List ℕ}, palindrome l → (List.map (fun n => ↑n) l).Palindrome) →
       ∀ {n : ℕ}, palindrome (Nat.digits 10 n) → Even (Nat.digits 10 n).length → 11 ∣ n
   ```

24. `AbsoluteValue.exists_partition_int`

   ```lean
   ∀ (sub : ℤ → ℤ → ℤ),
     (∀ (m n : ℤ), ↑(sub m n) = ↑m - ↑n) →
       ∀ (n : ℕ) {ε : ℝ},
         0 < ε →
           ∀ {b : ℤ},
             b ≠ 0 → ∀ (A : Fin n → ℤ), ∃ t, ∀ (i₀ i₁ : Fin n), t i₀ = t i₁ → ↑|sub (A i₁ % b) (A i₀ % b)| < |b| • ε
   ```

25. `MvPolynomial.totalDegree_mul_of_isDomain`

   ```lean
   ∀ {R : Type u_1} [inst : CommSemiring R] {σ : Type u_2} (mul : MvPolynomial σ R → MvPolynomial σ R → MvPolynomial σ R),
     (∀ {m : MonomialOrder σ} {f g : MvPolynomial σ R}, f ≠ 0 → g ≠ 0 → m.degree (mul f g) = m.degree f + m.degree g) →
       ∀ {f g : MvPolynomial σ R}, f ≠ 0 → g ≠ 0 → (mul f g).totalDegree = f.totalDegree + g.totalDegree
   ```

26. `AbsoluteValue.exists_partition_int`

   ```lean
   ∀ (smul : ℤ → ℝ → ℝ),
     (∀ (r : ℤ) (x : ℝ), smul r x = (algebraMap ℤ ℝ) r * x) →
       ∀ (n : ℕ) {ε : ℝ},
         0 < ε →
           ∀ {b : ℤ}, b ≠ 0 → ∀ (A : Fin n → ℤ), ∃ t, ∀ (i₀ i₁ : Fin n), t i₀ = t i₁ → ↑|A i₁ % b - A i₀ % b| < smul |b| ε
   ```

27. `CategoryTheory.Types.isCardinalPresentable_iff`

   ```lean
   ∀ (hasCardinalLT : Cardinal.{u} → Prop) {X : Type u},
     (∀ (κ : Cardinal.{u}), HasCardinalLT (↑Set.univ) κ ↔ hasCardinalLT κ) →
       (∀ {κ : Cardinal.{u}}, hasCardinalLT κ → ∀ [inst : Fact κ.IsRegular], CategoryTheory.IsCardinalPresentable X κ) →
         ∀ (κ : Cardinal.{u}) [inst : Fact κ.IsRegular], CategoryTheory.IsCardinalPresentable X κ ↔ hasCardinalLT κ
   ```

28. `HomologicalComplex.mapBifunctorMapHomotopy.comm₁`

   ```lean
   ∀ {C₁ : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C₁] [inst_1 : CategoryTheory.Preadditive C₁]
     {C₂ : Type u_2} [inst_2 : CategoryTheory.Category.{v_2, u_2} C₂] [inst_3 : CategoryTheory.Preadditive C₂]
     {D : Type u_3} [inst_4 : CategoryTheory.Category.{v_3, u_3} D] [inst_5 : CategoryTheory.Preadditive D] {I₁ : Type u_4}
     {I₂ : Type u_5} {J : Type u_6} [inst_6 : DecidableEq J]
     (mapBifunctorMap :
       {c₁ : ComplexShape I₁} →
         {c₂ : ComplexShape I₂} →
           [inst_7 : CategoryTheory.Limits.HasZeroMorphisms C₁] →
             [inst_8 : CategoryTheory.Limits.HasZeroMorphisms C₂] →
               [inst_9 : CategoryTheory.Preadditive D] →
                 {K₁ L₁ : HomologicalComplex C₁ c₁} →
                   {K₂ L₂ : HomologicalComplex C₂ c₂} →
                     (K₁ ⟶ L₁) →
                       (K₂ ⟶ L₂) →
                         (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) →
                           [inst_10 : F.PreservesZeroMorphisms] →
                             [inst_11 : ∀ (X₁ : C₁), (F.obj X₁).PreservesZeroMorphisms] →
                               (c : ComplexShape J) →
                                 [inst_12 : TotalComplexShape c₁ c₂ c] →
                                   [inst_13 : K₁.HasMapBifunctor K₂ F c] →
                                     [inst_14 : L₁.HasMapBifunctor L₂ F c] →
                                       [inst_15 : DecidableEq J] → K₁.mapBifunctor K₂ F c ⟶ L₁.mapBifunctor L₂ F c),
     (∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {K₂ L₂ : HomologicalComplex C₂ c₂}
         (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D))
         [inst_7 : F.PreservesZeroMorphisms] [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).PreservesZeroMorphisms] (c : ComplexShape J)
         [inst_9 : TotalComplexShape c₁ c₂ c] [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c]
         (i₁ : I₁) (i₂ : I₂) (j : J) (h : c₁.π c₂ c (i₁, i₂) = j),
         CategoryTheory.CategoryStruct.comp (K₁.ιMapBifunctor K₂ F c i₁ i₂ j h) ((mapBifunctorMap f₁ f₂ F c).f j) =
           CategoryTheory.CategoryStruct.comp ((F.map (f₁.f i₁)).app (K₂.X i₂))
             (CategoryTheory.CategoryStruct.comp ((F.obj (L₁.X i₁)).map (f₂.f i₂)) (L₁.ιMapBifunctor L₂ F c i₁ i₂ j h))) →
       ∀ {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {K₁ L₁ : HomologicalComplex C₁ c₁} {f₁ f₁' : K₁ ⟶ L₁}
         (h₁ : Homotopy f₁ f₁') {K₂ L₂ : HomologicalComplex C₂ c₂} (f₂ : K₂ ⟶ L₂)
         (F : CategoryTheory.Functor C₁ (CategoryTheory.Functor C₂ D)) [inst_7 : F.Additive]
         [inst_8 : ∀ (X₁ : C₁), (F.obj X₁).Additive] (c : ComplexShape J) [inst_9 : TotalComplexShape c₁ c₂ c]
         [inst_10 : K₁.HasMapBifunctor K₂ F c] [inst_11 : L₁.HasMapBifunctor L₂ F c] (j : J),
         (mapBifunctorMap f₁ f₂ F c).f j =
           CategoryTheory.CategoryStruct.comp ((K₁.mapBifunctor K₂ F c).d j (c.next j))
                 (HomologicalComplex.mapBifunctorMapHomotopy.hom₁ h₁ f₂ F c (c.next j) j) +
               CategoryTheory.CategoryStruct.comp (HomologicalComplex.mapBifunctorMapHomotopy.hom₁ h₁ f₂ F c j (c.prev j))
                 ((L₁.mapBifunctor L₂ F c).d (c.prev j) j) +
             (mapBifunctorMap f₁' f₂ F c).f j
   ```

29. `exists_finset_linearIndependent_of_le_finrank`

   ```lean
   ∀ (le : ℕ → ℕ → Prop),
     (∀ {a : ℕ}, le a 0 ↔ a = 0) →
       (∀ {a b c : ℕ}, le a b → b = c → le a c) →
         (∀ {m n : ℕ}, ↑m ≤ ↑n ↔ le m n) →
           ∀ {R : Type u} [inst : Semiring R] {M : Type v} [inst_1 : AddCommMonoid M] [inst_2 : Module R M] {n : ℕ},
             le n (Module.finrank R M) → ∃ s, s.card = n ∧ LinearIndependent R Subtype.val
   ```

30. `CochainComplex.exactAt_op`

   ```lean
   ∀ {C : Type u_1} [inst : CategoryTheory.Category.{v_1, u_1} C] [inst_1 : CategoryTheory.Preadditive C]
     (exactAt : {c : ComplexShape ℤ} → HomologicalComplex Cᵒᵖ c → ℤ → Prop),
     (∀ {c : ComplexShape ℤ} (K : HomologicalComplex Cᵒᵖ c) (i j k : ℤ),
         c.prev j = i → c.next j = k → (exactAt K j ↔ (K.sc' i j k).Exact)) →
       ∀ {K : CochainComplex C ℤ} {n : ℤ},
         HomologicalComplex.ExactAt K n →
           ∀ (m : ℤ),
             autoParam (n + m = 0) CochainComplex.exactAt_op._auto_1 →
               exactAt ((CochainComplex.opEquivalence C).functor.obj (Opposite.op K)) m
   ```
