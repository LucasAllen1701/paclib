# The first run of `paclib join`: 30 general lemmas, marked

2026-12-30. Drawn at random from the 78 that the first run kept ([join.md](join.md) §7), by `scripts/gen/join_sample.py marks joined 30`. Marked by Claude, by the rule
of §6 there. **3 of 30 are worth stating.**

**1. No: two unrelated norms on the same type.** Covers `RealAbsolutelyIntegrable.smul / h_ne_top`, `ComplexAbsolutelyIntegrable.smul / h_ne_top`.

```lean
∀ (A : Type) [inst : Norm A] (c : A) (d : ℕ) [inst_2 : RCLike A] (f : EuclideanSpace' d → A),
  ‖c‖ > 0 → UnsignedLebesgueIntegral (EReal.abs_fun f) < ⊤ → ↑‖c‖ * UnsignedLebesgueIntegral (EReal.abs_fun f) ≠ ⊤
```

**2. No: one call (`Set.left_mem_Icc`).** Covers `Imo2014P6.Witness.r_eq_g1_param / h4`, `Imo2014P6.Witness.r_eq_g1_param / h3`.

```lean
∀ (tmax : {L : Finset Imo2014P6.Line} → Imo2014P6.EdgeCtx L → ℝ),
  (∀ {L : Finset Imo2014P6.Line} (E : Imo2014P6.EdgeCtx L), tmax E ≤ E.Tmax) →
    ∀ {L B : Finset Imo2014P6.Line} {ℓ : Imo2014P6.Line} (W : Imo2014P6.Witness L B ℓ) (s : ℝ) (hℓL : ℓ ∈ L)
      (hGP : Imo2014P6.GeneralPosition L),
      (∀ u ∈ Set.Icc (tmax (W.g1ctx hGP hℓL)) (W.g1ctx hGP hℓL).Tmax, s ≤ u) → s ≤ tmax (W.g1ctx hGP hℓL)
```

**3. No: the original is not proved (`sorry`).** Covers `RiemannIntegrableOn.add`, `PiecewiseConstantOn.add`.

```lean
∀ (riemannIntegrableOn : (ℝ → ℝ) → BoundedInterval → Prop) {I : BoundedInterval} {f g : ℝ → ℝ},
  riemannIntegrableOn (f + g) I
```

**4. No: the original is not proved (`sorry`).** Covers `Chapter3.SetTheory.Set.subset_union_subset`, `Chapter3.SetTheory.Set.union_comm`, `Chapter3.SetTheory.Set.union_congr_right`, `Chapter3.SetTheory.Set.union_congr_left`.

```lean
∀ [inst : Chapter3.SetTheory] (eq : Chapter3.Set → Chapter3.Set → Prop) {A B A' B' : Chapter3.Set}, eq (A' ∪ B') (A ∪ B)
```

**5. No: could go either way: the hypothesis describes the limit in more words than one would use.** Covers `Chapter9.right_limit.conv`, `Chapter9.left_limit.conv`.

```lean
∀ (f : ℝ → ℝ) (a : ℕ → ℝ) (right_limit : Set ℝ → (ℝ → ℝ) → ℝ → ℝ) (X : Set ℝ) (x₀ : ℝ) (ioi : ℝ → Set ℝ) (choose : ℝ)
  (rightLimitExists : Set ℝ → (ℝ → ℝ) → ℝ → Prop),
  (∀ {X : Set ℝ} {f : ℝ → ℝ} {x₀ L : ℝ},
      Chapter9.AdherentPt x₀ (X ∩ ioi x₀) →
        Filter.Tendsto f (nhdsWithin x₀ (X ∩ ioi x₀)) (nhds L) → rightLimitExists X f x₀ ∧ right_limit X f x₀ = L) →
    Chapter9.AdherentPt x₀ (X ∩ ioi x₀) →
      Filter.Tendsto f (nhdsWithin x₀ (X ∩ ioi x₀)) (nhds choose) →
        (∀ (n : ℕ), a n ∈ X ∩ ioi x₀) →
          Filter.Tendsto a Filter.atTop (nhds x₀) →
            Filter.Tendsto (fun n => f (a n)) Filter.atTop (nhds (right_limit X f x₀))
```

**6. No: the original is not proved (`sorry`).** Covers `RiemannIntegrableOn.indicator_of_elem`, `PiecewiseConstantOn.indicator_of_elem`.

```lean
∀ (riemannIntegrableOn : (ℝ → ℝ) → BoundedInterval → Prop) {I : BoundedInterval} {E : Set ℝ},
  riemannIntegrableOn E.indicator' I
```

**7. Yes.** Covers `Imo2019P2.Imo2019q2Cfg.Q₁_mem_ω`, `Imo2019P2.Imo2019q2Cfg.P_mem_ω`.

```lean
∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] [hd2 : Fact (Module.finrank ℝ V = 2)]
  {Pt : Type u_2} [inst_2 : MetricSpace Pt] [inst_3 : NormedAddTorsor V Pt] (q₁ : Imo2019P2.Imo2019q2Cfg V Pt → Pt),
  (∀ (cfg : Imo2019P2.Imo2019q2Cfg V Pt) [inst_4 : Module.Oriented ℝ V (Fin 2)],
      2 • ∡ cfg.Q (q₁ cfg) cfg.A₂ = 2 • ∡ cfg.Q cfg.P cfg.A₂) →
    ∀ (cfg : Imo2019P2.Imo2019q2Cfg V Pt), q₁ cfg ∈ cfg.ω
```

**8. No: one call of the file's own monotonicity lemma.** Covers `RealAbsolutelyIntegrable.add / h_mono_1`, `RealAbsolutelyIntegrable.sub / h_mono`.

```lean
∀ {d : ℕ} (add : (EuclideanSpace' d → ℝ) → (EuclideanSpace' d → ℝ) → EuclideanSpace' d → ℝ)
  {f g : EuclideanSpace' d → ℝ},
  (∀ (x : EuclideanSpace' d), EReal.abs_fun (add f g) x ≤ (EReal.abs_fun f + EReal.abs_fun g) x) →
    UnsignedAbsolutelyIntegrable (EReal.abs_fun f) →
      UnsignedAbsolutelyIntegrable (EReal.abs_fun g) →
        UnsignedMeasurable (EReal.abs_fun (add f g)) →
          UnsignedLebesgueIntegral (EReal.abs_fun (add f g)) ≤
            UnsignedLebesgueIntegral (EReal.abs_fun f + EReal.abs_fun g)
```

**9. No: could go either way: one step from its hypothesis.** Covers `Differentiable.dimH_range_le`, `ContDiff.dimH_range_le`.

```lean
∀ (F : Type u_1) [inst : NormedAddCommGroup F] (E : Type u_2) (f : E → F) [inst_2 : NormedAddCommGroup E]
  [inst_3 : NormedSpace ℝ E],
  dimH (f '' Set.univ) ≤ dimH Set.univ → ∀ [inst_4 : FiniteDimensional ℝ E], dimH (Set.range f) ≤ ↑(Module.finrank ℝ E)
```

**10. No: `Finset.single_le_sum` with a step for the absolute value.** Covers `Imo2014P6.EdgeCtx.lows_nonempty / h1_1`, `Imo2014P6.EdgeCtx.upps_nonempty / h1_1`.

```lean
∀ (upps : Finset Imo2014P6.Line → (Imo2014P6.Line → Bool) → Imo2014P6.Line → Finset Imo2014P6.Line)
  {L : Finset Imo2014P6.Line} (E : Imo2014P6.EdgeCtx L),
  ∀ m ∈ upps L E.σ E.ℓ, |E.ℓ.crossT m| ≤ ∑ m' ∈ upps L E.σ E.ℓ, |E.ℓ.crossT m'|
```

**11. No: an `if` is simplified, no more.** Covers `Imo2014P6.Witness.b_ne_r / h'_3`, `Imo2014P6.Witness.b_ne_r / h'_1`.

```lean
∀ (tmax : {L : Finset Imo2014P6.Line} → Imo2014P6.EdgeCtx L → ℝ) (false : Bool) {L B : Finset Imo2014P6.Line}
  {ℓ : Imo2014P6.Line} (W : Imo2014P6.Witness L B ℓ) (hℓL : ℓ ∈ L) (hGP : Imo2014P6.GeneralPosition L),
  (W.g1 hGP hℓL).param (W.bT hGP hℓL) =
      (W.g1 hGP hℓL).param (if false = false then tmax (W.g1ctx hGP hℓL) else (W.g1ctx hGP hℓL).Tmax) →
    (W.g1 hGP hℓL).param (W.bT hGP hℓL) = (W.g1 hGP hℓL).param (tmax (W.g1ctx hGP hℓL))
```

**12. No: membership in a pair, with a hypothesis `x = x`.** Covers `Imo2020P4.Company.le_high_of_mem_path / hx'`, `Imo2020P4.Company.graph_isAcyclic / hx'`, `Imo2020P4.Company.low_le_of_mem_path / hx'`.

```lean
∀ {n : ℕ} (min : (l : List (Fin (n ^ 2))) → l ≠ [] → Fin (n ^ 2)) (min2 : Fin (n ^ 2)) {k : ℕ}
  {c : Imo2020P4.Company n k} {l h : Fin (n ^ 2)} {p : c.graph.Walk l h} (hp' : p.support ≠ []) (x y : Fin (n ^ 2)),
  min2 = min p.support hp' →
    min p.support hp' = min p.support hp' →
      p.toSubgraph.neighborSet min2 = {x, y} → x ∈ p.toSubgraph.neighborSet (min p.support hp')
```

**13. Yes.** Covers `Imo2004P3.tile_parities / e2`, `Imo2004P3.tile_parities / e1`.

```lean
∀ (snd : ℤ × ℤ → ℤ) (τ : Finset (ℤ × ℤ)) (t : ℤ × ℤ),
  (∀ (c : ℤ × ℤ), snd (c + t) = snd c + snd t) →
    {c ∈ Finset.image (fun x => x + t) τ | 4 ∣ snd c} = Finset.image (fun x => x + t) ({c ∈ τ | 4 ∣ snd c + snd t % 4})
```

**14. No: one call (`le_trans`).** Covers `Imo2014P6.EdgeCtx.exists_abs_le / h4_1`, `Imo2014P6.EdgeCtx.exists_abs_le / h4_2`.

```lean
∀ (a : Imo2014P6.Line → ℝ) {L : Finset Imo2014P6.Line} (E : Imo2014P6.EdgeCtx L) (r t : ℝ),
  dist (E.ℓ.param t) E.ℓ.base ≤ r → |t| * |a E.ℓ| ≤ dist (E.ℓ.param t) E.ℓ.base → |t| * |a E.ℓ| ≤ r
```

**15. No: could go either way: one call of Mathlib's lemma on dimension after `lt_of_le_of_lt`.** Covers `ContDiffOn.dense_compl_image_of_dimH_lt_finrank`, `DifferentiableOn.dense_compl_image_of_dimH_lt_finrank`.

```lean
∀ (F : Type u_1) [inst : NormedAddCommGroup F] (E : Type u_2) (f : E → F) (t : Set E) [inst_2 : NormedSpace ℝ F]
  [inst_3 : NormedAddCommGroup E], dimH (f '' t) ≤ dimH t → dimH t < ↑(Module.finrank ℝ F) → Dense (f '' t)ᶜ
```

**16. No: in substance `Filter.Tendsto.const_smul`.** Covers `RealAbsolutelyIntegrable.smul / hsmul_conv`, `ComplexAbsolutelyIntegrable.smul / hsmul_conv`.

```lean
∀ (A : Type w) [inst : Semiring A] [inst_1 : PseudoMetricSpace A] [inst_2 : IsSemitopologicalSemiring A] {d : ℕ}
  {f : EuclideanSpace' d → A} (c : A) (g : ℕ → EuclideanSpace' d → A) (x : EuclideanSpace' d),
  Filter.Tendsto (fun n => g n x) Filter.atTop (nhds (f x)) →
    Filter.Tendsto (fun n => c • g n x) Filter.atTop (nhds (c • f x))
```

**17. No: an `if` is simplified, no more.** Covers `Imo2014P6.Witness.b_ne_r / h1'`, `Imo2014P6.Witness.b_ne_r / h1'_2`.

```lean
∀ (false : Bool) (L B : Finset Imo2014P6.Line) (ℓ : Imo2014P6.Line) (W : Imo2014P6.Witness L B ℓ)
  (hGP : Imo2014P6.GeneralPosition L) (hℓL : ℓ ∈ L) (tmax : {L : Finset Imo2014P6.Line} → Imo2014P6.EdgeCtx L → ℝ),
  W.σ (W.g1 hGP hℓL) = false →
    W.bT hGP hℓL = tmax (W.g1ctx hGP hℓL) →
      (if false = true then (W.g1ctx hGP hℓL).Tmax else (W.g1ctx hGP hℓL).Tmin) = tmax (W.g1ctx hGP hℓL)
```

**18. No: could go either way, as number 15.** Covers `Differentiable.dense_compl_range_of_finrank_lt_finrank`, `ContDiff.dense_compl_range_of_finrank_lt_finrank`.

```lean
∀ (F : Type u_1) [inst : NormedAddCommGroup F] (E : Type u_2) (f : E → F) [inst_2 : NormedSpace ℝ F]
  [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℝ E],
  dimH (Set.range f) ≤ ↑(Module.finrank ℝ E) → Module.finrank ℝ E < Module.finrank ℝ F → Dense (Set.range f)ᶜ
```

**19. No: the original is not proved (`sorry`).** Covers `Chapter3.SetTheory.Set.compl_inter`, `Chapter3.SetTheory.Set.compl_union`.

```lean
∀ [inst : Chapter3.SetTheory] (inter union : Chapter3.Set → Chapter3.Set → Chapter3.Set) {A B X : Chapter3.Set},
  X \ inter A B = union (X \ A) (X \ B)
```

**20. No: the original is not proved (`sorry`).** Covers `Chapter3.SetTheory.Set.union_inter_cancel`, `Chapter3.SetTheory.Set.union_compl`.

```lean
∀ [inst : Chapter3.SetTheory] (A : Chapter3.Set) (inter : Chapter3.Set → Chapter3.Set → Chapter3.Set)
  (A_2 B : Chapter3.Set) (n n_2 n_3 n_4 n_5 : ℕ), A ∪ inter A_2 B = A_2
```

**21. No: the original is not proved (`sorry`).** Covers `Chapter3.SetTheory.Set.specify_subset`, `Chapter3.SetTheory.Set.inter_subset_right`, `Chapter3.SetTheory.Set.inter_subset_left`.

```lean
∀ [inst : Chapter3.SetTheory] (specify : Chapter3.Set) {A : Chapter3.Set}, specify ⊆ A
```

**22. No: the hypothesis is nearly the theorem.** Covers `IsometryEquiv.dimH_univ`, `ContinuousLinearEquiv.dimH_univ`.

```lean
∀ (X : Type u_1) [inst : EMetricSpace X] (Y : Type u_2) [inst_2 : EMetricSpace Y] (A : Type u_3)
  [inst_3 : EquivLike A X Y] (e : A), (∀ (e : A) (s : Set Y), dimH (⇑e ⁻¹' s) = dimH s) → dimH Set.univ = dimH Set.univ
```

**23. No: the hypothesis is nearly the theorem.** Covers `ProbabilityTheory.gaussianPDF_lt_top`, `ProbabilityTheory.gaussianPDF_ne_top`.

```lean
∀ (ne : ENNReal → ENNReal → Prop),
  (∀ {r : ℝ}, ne (ENNReal.ofReal r) ⊤) → ∀ {μ : ℝ} {v : NNReal} {x : ℝ}, ne (ProbabilityTheory.gaussianPDF μ v x) ⊤
```

**24. No: the original is not proved (`sorry`).** Covers `Chapter3.SetTheory.Set.inter_subset_left`, `Chapter3.SetTheory.Set.inter_self`.

```lean
∀ [inst : Chapter3.SetTheory] (subset : Chapter3.Set → Chapter3.Set → Prop) (A B : Chapter3.Set), subset (A ∩ B) A
```

**25. No: the hypothesis is much longer than the theorem.** Covers `ContinuousAlternatingMap.cpolynomialAt_apply`, `ContinuousAlternatingMap.analyticAt_apply`.

```lean
∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} [inst_1 : NormedAddCommGroup E]
  [inst_2 : NormedSpace 𝕜 E] {F : Type u_3} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace 𝕜 F] {ι : Type u_5}
  [inst_5 : Fintype ι] (analyticAt : (E [⋀^ι]→L[𝕜] F × (ι → E) → F) → E [⋀^ι]→L[𝕜] F × (ι → E) → Prop),
  (∀ {x : E [⋀^ι]→L[𝕜] F × (ι → E)},
      CPolynomialAt 𝕜 (fun p => p.1 p.2) ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜) x.1, x.2) →
        CPolynomialAt 𝕜 (fun p => ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜) p.1, p.2)) x →
          analyticAt
            ((fun p => p.1 p.2) ∘ fun p => ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜) p.1, p.2)) x) →
    ∀ {f : E [⋀^ι]→L[𝕜] F × (ι → E)}, analyticAt (fun p => p.1 p.2) f
```

**26. Yes.** Covers `MapClusterPt.prodMap`, `MapClusterPt.curry_prodMap`.

```lean
∀ {X : Type u} [inst : TopologicalSpace X] {Y : Type v} [inst_1 : TopologicalSpace Y] {α : Type u_2} {β : Type u_3}
  (curry : Filter α → Filter β → Filter (α × β)),
  (∀ {l : Filter α} {m : Filter β}, l.curry m ≤ curry l m) →
    ∀ {f : α → X} {g : β → Y} {la : Filter α} {lb : Filter β} {x : X} {y : Y},
      MapClusterPt x la f → MapClusterPt y lb g → MapClusterPt (x, y) (curry la lb) (Prod.map f g)
```

**27. No: one call (`not_le`).** Covers `eq_of_length_zero_of_Icc / hab'`, `riemann_integral_eq_iff_of_integrable / this_2`.

```lean
∀ (lt le : ℝ → ℝ → Prop), (∀ {a b : ℝ}, ¬le a b ↔ lt b a) → ∀ {I : BoundedInterval}, ¬le I.a I.b → lt I.b I.a
```

**28. No: the same variables twice.** Covers `Jordan_outer_measure_prod_le / hm₁`, `Jordan_outer_measure_prod_le / hm₂`.

```lean
∀ (d₁ : ℕ) (E₁ : Set (EuclideanSpace' d₁)) (hE₁ : JordanMeasurable E₁) (ε : ℝ) (d₁_2 : ℕ)
  (E₁_2 : Set (EuclideanSpace' d₁_2)) (hE₁_2 : JordanMeasurable E₁_2) (d₂ : ℕ) (E₂ : Set (EuclideanSpace' d₂))
  (hE₂ : JordanMeasurable E₂),
  0 < min 1 (ε / (hE₁_2.measure + hE₂.measure + 1)) →
    Jordan_outer_measure E₁ < hE₁.measure + min 1 (ε / (hE₁_2.measure + hE₂.measure + 1))
```

**29. No: the original is not proved (`sorry`).** Covers `Chapter3.SetTheory.Set.subset_inter_subset`, `Chapter3.SetTheory.Set.inter_comm`.

```lean
∀ [inst : Chapter3.SetTheory] (subset : Chapter3.Set → Chapter3.Set → Prop) {A B A' B' : Chapter3.Set},
  subset (A' ∩ B') (A ∩ B)
```

**30. No: one call (`collinear_insert_of_mem_affineSpan_pair`).** Covers `Imo2024P4.Imo2024q4Cfg.A_notMem_BC / h'`, `Imo2024P4.Imo2024q4Cfg.collinear_XBC`, `Imo2024P4.Imo2024q4Cfg.X_ne_P / hc`.

```lean
∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V] {Pt : Type u_2}
  [inst_2 : MetricSpace Pt] [inst_3 : NormedAddTorsor V Pt] (x : Imo2024P4.Imo2024q4Cfg V Pt → Pt)
  (cfg : Imo2024P4.Imo2024q4Cfg V Pt), x cfg ∈ line[ℝ, cfg.B, cfg.C] → Collinear ℝ {x cfg, cfg.B, cfg.C}
```
