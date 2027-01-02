# The second run of `paclib join`: what it found, marked

2026-12-30. All 8 general lemmas that the second run kept, and 20 of its 36 cases, drawn by `scripts/gen/join_sample.py marks` ([join.md](join.md) §9). Marked
by Claude, by the rule of §6 there.

## General lemmas: 4 of 8 are worth stating

**1. No: a new variable for the outer map, so it says what `HasFDerivAtFilter.comp` says.** Covers `HasFDerivAtFilter.fst`, `HasFDerivAtFilter.snd`.

```lean
∀ (𝕜 : Type u_1) [inst : NontriviallyNormedField 𝕜] (E : Type u_2) [inst_2 : NormedAddCommGroup E]
  [inst_3 : NormedSpace 𝕜 E] (F : Type u_3) [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace 𝕜 F] (F_2 : Type u_4)
  (G : Type u_5) (fst : F_2 × G → F) (f₂ : E → F_2 × G) [inst_6 : NormedAddCommGroup F_2]
  [inst_7 : NormedAddCommGroup G] [inst_8 : NormedSpace 𝕜 F_2] [inst_9 : NormedSpace 𝕜 G] (fst_2 : F_2 × G →L[𝕜] F)
  (f₂' : E →L[𝕜] F_2 × G) (L : Filter (E × E)),
  (∀ {L : Filter ((F_2 × G) × F_2 × G)}, HasFDerivAtFilter fst fst_2 L) →
    HasFDerivAtFilter f₂ f₂' L → HasFDerivAtFilter (fun x => fst (f₂ x)) (fst_2 ∘SL f₂') L
```

**2. Yes: moving a sum over `ZMod 5` by `n`, instead of by 2 and by 3. The two proofs are copies of each other.** Covers `Usa2011P2.key_identity / h2`, `Usa2011P2.key_identity / h3`.

```lean
∀ (n : ZMod 5) (X : ZMod 5 → ZMod 5), ∑ i, i * X (i + n) = ∑ j, (j - n) * X j
```

**3. Yes: powers of any root of `x ^ 2 = x + 1` satisfy the Fibonacci recurrence.** Covers `Real.geom_goldenRatio_isSol_fibRec`, `Real.geom_goldenConj_isSol_fibRec`.

```lean
∀ (goldenRatio : ℝ), goldenRatio ^ 2 = goldenRatio + 1 → Real.fibRec.IsSolution fun x => goldenRatio ^ x
```

**4. No: trivial, although it covers four steps: `positivity` proves it.** Covers `Imo1979P5.imo1979_p5 / t2`, `Imo1979P5.imo1979_p5 / t3`, `Imo1979P5.imo1979_p5 / t4`, `Imo1979P5.imo1979_p5 / t5`.

```lean
∀ (n n2 : ℝ), 0 < n → ∀ (a x2 : ℝ), x2 ≥ 0 → 0 ≤ n * (a - n2) ^ 2 * x2
```

**5. Yes: a function that commutes with conjugation is real on real numbers. It covers seven theorems of Mathlib.** Covers `Complex.ofReal_sinh_ofReal_re`, `Complex.ofReal_cosh_ofReal_re`, `Complex.ofReal_cot_ofReal_re`, `Complex.ofReal_cos_ofReal_re`, `Complex.ofReal_sin_ofReal_re`, `Complex.ofReal_tanh_ofReal_re`, `Complex.ofReal_tan_ofReal_re`.

```lean
∀ (sinh : ℂ → ℂ), (∀ (x : ℂ), sinh ((starRingEnd ℂ) x) = (starRingEnd ℂ) (sinh x)) → ∀ (x : ℝ), ↑(sinh ↑x).re = sinh ↑x
```

**6. Yes: from `k` to `k + 3` for `1 ≤ k`, once instead of twice. The `3 * m` in it is not needed.** Covers `Imo1993P3.solvable_three_mul_add_two / h`, `Imo1993P3.solvable_three_mul_add_one / h`.

```lean
∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), Imo1993P3.Solvable (3 * m + n) → Imo1993P3.Solvable (3 * m + n + 3)
```

**7. No: one composition of continuous maps.** Covers `ContinuousMap.instContinuousMulOfLocallyCompactSpace / h1`, `ContinuousMap.instContinuousMulOfLocallyCompactSpace / h2`.

```lean
∀ {α : Type u_1} [inst : TopologicalSpace α] [LocallyCompactSpace α] {β : Type u_2} [inst_2 : TopologicalSpace β]
  (fst : C(α, β) × C(α, β) → C(α, β)), Continuous fst → Continuous fun x => (fst x.1) x.2
```

**8. No: the set of the conclusion is the set of the hypothesis with `r = 1`.** Covers `Valuation.isOpen_integer`, `Valuation.isClopen_integer`, `Valuation.isClopen_valuationSubring`, `Valuation.isClosed_valuationSubring`, `Valuation.isClosed_integer`.

```lean
∀ {R : Type u_1} [inst : Ring R] (isClopen : Set R → Prop) {Γ₀ : Type u_3} [inst_1 : LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation R Γ₀}, (∀ {r : (↑v).ValueGroup₀}, r ≠ 0 → isClopen {x | v.restrict x ≤ r}) → isClopen ↑v.integer
```

## Cases: 15 of 20 are useful

*Known* means that the proof of the covered statement is already a call of the other one, so nothing is left to do.

**1. Yes: known: Mathlib proves the others by the first.** Covers `Finset.product_subset_product`, `Finset.product_subset_product_left`, `Finset.product_subset_product_right`.

```lean
∀ {α : Type u_1} {β : Type u_2} {s s' : Finset α} {t t' : Finset β}, s ⊆ s' → t ⊆ t' → s ×ˢ t ⊆ s' ×ˢ t'
```

**2. Yes: known: their proofs use the first.** Covers `Usa2024P2.pushDown_eq_self_of_not_affected`, `Usa2024P2.pushDown_eq_self_of_card_ge_ne`, `Usa2024P2.pushDown_eq_self_of_card_gt`.

```lean
∀ {f : Usa2024P2.Signature → ℕ} {v w : Usa2024P2.Signature},
  w ≠ v → ¬(w ⊆ v ∧ Finset.card w + 1 = Finset.card v) → Usa2024P2.pushDown f v w = f w
```

**3. No: both sides unfold to `⊥`, so one is a case of the other without saying anything about it.** Covers `Interval.mul_bot`, `Interval.bot_mul`, `Interval.bot_div`, `Interval.div_bot`.

```lean
∀ {α : Type u_2} [inst : Preorder α] [inst_1 : Mul α] [inst_2 : MulLeftMono α] [inst_3 : MulRightMono α]
  (s : Interval α), s * ⊥ = ⊥
```

**4. Yes: new: the inverse of the identity, from the general lemma.** Covers `ContinuousLinearMap.inverse_eq`, `ContinuousLinearMap.inverse_id`.

```lean
∀ {R : Type u_1} {M : Type u_2} {M₂ : Type u_3} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace M₂]
  [inst_2 : Semiring R] [inst_3 : AddCommMonoid M] [inst_4 : Module R M] [inst_5 : AddCommMonoid M₂]
  [inst_6 : Module R M₂] {f : M →L[R] M₂} {g : M₂ →L[R] M},
  f ∘SL g = ContinuousLinearMap.id R M₂ → g ∘SL f = ContinuousLinearMap.id R M → f.inverse = g
```

**5. Yes: known.** Covers `tprod_eq_of_filter_le`, `tprod_eq_of_multipliable_unconditional`.

```lean
∀ {α : Type u_1} {β : Type u_2} [inst : CommMonoid α] [inst_1 : TopologicalSpace α] {f : β → α} [T2Space α]
  {L₁ L₂ : SummationFilter β} [L₁.NeBot],
  L₁.filter ≤ L₂.filter → Multipliable f L₂ → ∏'[L₁] (b : β), f b = ∏'[L₂] (b : β), f b
```

**6. Yes: known: the step is that call.** Covers `MeasureTheory.AEStronglyMeasurable.convolution_integrand`, `MeasureTheory.Integrable.convolution_integrand / h_meas`.

```lean
∀ {𝕜 : Type u𝕜} {G : Type uG} {E : Type uE} {E' : Type uE'} {F : Type uF} [inst : NormedAddCommGroup E]
  [inst_1 : NormedAddCommGroup E'] [inst_2 : NormedAddCommGroup F] {f : G → E} {g : G → E'}
  [inst_3 : NontriviallyNormedField 𝕜] [inst_4 : NormedSpace 𝕜 E] [inst_5 : NormedSpace 𝕜 E'] [inst_6 : NormedSpace 𝕜 F]
  (L : E →L[𝕜] E' →L[𝕜] F) [inst_7 : MeasurableSpace G] {μ ν : MeasureTheory.Measure G} [inst_8 : AddGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] [MeasureTheory.SFinite μ] [μ.IsAddRightInvariant] [MeasureTheory.SFinite ν],
  MeasureTheory.AEStronglyMeasurable f ν →
    MeasureTheory.AEStronglyMeasurable g μ →
      MeasureTheory.AEStronglyMeasurable (fun p => (L (f p.2)) (g (p.1 - p.2))) (μ.prod ν)
```

**7. Yes: known.** Covers `Usa2024P2.iterate_pushDown_eq_self_of_not_affected`, `Usa2024P2.iterate_pushDown_eq_self_of_card_gt`, `Usa2024P2.iterate_pushDown_eq_self_of_card_ge_ne`.

```lean
∀ (f : Usa2024P2.Signature → ℕ) (v w : Usa2024P2.Signature) (n : ℕ),
  w ≠ v → ¬(w ⊆ v ∧ Finset.card w + 1 = Finset.card v) → (fun g => Usa2024P2.pushDown g v)^[n] f w = f w
```

**8. Yes: new: natural and integer multiples from the general one. A comment in Mathlib says the same.** Covers `ContinuousMap.smul_comp`, `ContinuousMap.nsmul_comp`, `ContinuousMap.zsmul_comp`.

```lean
∀ {α : Type u_1} {β : Type u_2} [inst : TopologicalSpace α] [inst_1 : TopologicalSpace β] {R : Type u_3} {M : Type u_5}
  [inst_2 : TopologicalSpace M] [inst_3 : SMul R M] [inst_4 : ContinuousConstSMul R M] (r : R) (f : C(β, M))
  (g : C(α, β)), (r • f).comp g = r • f.comp g
```

**9. No: as number 3.** Covers `Interval.add_bot`, `Interval.bot_add`, `Interval.sub_bot`, `Interval.bot_sub`.

```lean
∀ {α : Type u_2} [inst : Preorder α] [inst_1 : Add α] [inst_2 : AddLeftMono α] [inst_3 : AddRightMono α]
  (s : Interval α), s + ⊥ = ⊥
```

**10. Yes: new: 50 instead of the size of `u`.** Covers `Usa2024P2.fillRank_eq_self_on_supersets_of_card_lt`, `Usa2024P2.fillRank_eq_self_of_high`.

```lean
∀ {k : ℕ} {f : Usa2024P2.Signature → ℕ} {u w : Usa2024P2.Signature},
  k < Finset.card u → u ⊆ w → Usa2024P2.fillRank k f w = f w
```

**11. Yes: new: the same step for `k` and for 3, proved twice.** Covers `Usa2026P6.quotient_eq_three_aux / hbb'`, `Usa2026P6.fib_pair_aux / hbb'`.

```lean
∀ {a b : ℕ} (k : ℕ), a ^ 2 + b ^ 2 + 1 = a * b * k → b * (k * a - b) = a ^ 2 + 1
```

**12. No: as number 3, with `∅`.** Covers `Finset.product_empty`, `Finset.empty_product`.

```lean
∀ {α : Type u_1} {β : Type u_2} (s : Finset α), s ×ˢ ∅ = ∅
```

**13. No: as number 3, with `none`.** Covers `Option.map₂_none_right`, `Option.map₂_none_left`.

```lean
∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (f : α → β → γ) (a : Option α), Option.map₂ f a none = none
```

**14. Yes: known: the step is that call.** Covers `Usa2018P3.pow_multiplicity_totient_dvd_powSum`, `Usa2018P3.usa2018_p3 / hdvd`.

```lean
∀ {p : ℕ}, Nat.Prime p → ∀ (n : ℕ), 2 ≤ n → p ∣ n → ∀ (k : ℕ), p ^ multiplicity p n.totient ∣ Usa2018P3.powSum n k
```

**15. Yes: new, as number 8.** Covers `ContinuousMap.coe_smul`, `ContinuousMap.coe_nsmul`, `ContinuousMap.coe_zsmul`.

```lean
∀ {α : Type u_1} [inst : TopologicalSpace α] {R : Type u_3} {M : Type u_5} [inst_1 : TopologicalSpace M]
  [inst_2 : SMul R M] [inst_3 : ContinuousConstSMul R M] (c : R) (f : C(α, M)), ⇑(c • f) = c • ⇑f
```

**16. Yes: new, as number 8.** Covers `ContinuousMap.smul_apply`, `ContinuousMap.nsmul_apply`, `ContinuousMap.zsmul_apply`.

```lean
∀ {α : Type u_1} [inst : TopologicalSpace α] {R : Type u_3} {M : Type u_5} [inst_1 : TopologicalSpace M]
  [inst_2 : SMul R M] [inst_3 : ContinuousConstSMul R M] (c : R) (f : C(α, M)) (a : α), (c • f) a = c • f a
```

**17. Yes: known.** Covers `MeasureTheory.ae_eq_condLExp₀`, `MeasureTheory.ae_eq_condLExp`.

```lean
∀ {Ω : Type u_1} {mΩ₀ mΩ : MeasurableSpace Ω} {Y : Ω → ENNReal} (hm : mΩ ≤ mΩ₀) {P : MeasureTheory.Measure Ω}
  [hσ : MeasureTheory.SigmaFinite (P.trim hm)] (X : Ω → ENNReal),
  AEMeasurable Y (P.trim hm) →
    (∀ (s : Set Ω), MeasurableSet s → ∫⁻ (ω : Ω) in s, Y ω ∂P = ∫⁻ (ω : Ω) in s, X ω ∂P) → Y =ᵐ[P] P⁻[X | mΩ]
```

**18. Yes: known in effect: a monotone map is monotone on a set.** Covers `Set.IsPWO.image_of_monotoneOn`, `Set.IsPWO.image_of_monotone`.

```lean
∀ {α : Type u_2} {β : Type u_3} [inst : Preorder α] [inst_1 : Preorder β] {s : Set α},
  s.IsPWO → ∀ {f : α → β}, MonotoneOn f s → (f '' s).IsPWO
```

**19. No: trivial, and it mixes up numbers and their casts.** Covers `Usa2019P5.Writable.exists_rep / h2`, `Usa2019P5.Writable.exists_rep / h2`.

```lean
∀ {m n p : ℕ}, p ∣ m → ↑p ∣ ↑n → p ∣ m.gcd n
```

**20. Yes: new: the lemma for `SubMulAction` from the one for `SetLike`.** Covers `SetLike.val_smul`, `SubMulAction.val_smul`.

```lean
∀ {S : Type u'} {R : Type u} {M : Type v} [inst : SMul R M] [inst_1 : SetLike S M] [hS : SMulMemClass S R M] (s : S)
  (r : R) (x : ↥s), ↑(r • x) = r • ↑x
```
