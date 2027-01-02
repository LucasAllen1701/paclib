# Marks for the lemmas of `factor.py`

The bar and what *worth having* means are in [factor.md](factor.md) §4. Claude gave the marks. Each block is what the tool wrote, without the docstring.

## First run

10 of 20 are worth having.

**No**: `2 * t + 1` is always odd, so the hypothesis says nothing, and it should be about any odd number. `Compfiles.UK2024R1P4`, 2 calls.

```lean
theorem Odd.coprime_two (n : ℕ) {t : ℕ} (h_a1_odd : Odd (2 * t + 1)) : Nat.Coprime (2 ^ (n - 2))
    (2 * t + 1) :=
  (Nat.coprime_two_left.mpr h_a1_odd).pow_left _
```

**Yes**: an edge that is not on a walk is still there when the edges of the walk are deleted. `Compfiles.Imo1991P4`, 4 calls.

```lean
theorem mem_edgeSet_deleteEdges_coe_toFinset_edges {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {s₀ t : V} {w : H.Walk s₀ t} {e : Sym2 V} (he : e ∈ H.edgeSet) (h : e ∉ w.edges) : e ∈
    (H.deleteEdges (↑w.edges.toFinset)).edgeSet :=
  mem_edgeSet_deleteEdges.mpr ⟨he, by simpa using h⟩
```

**No**: close. One would say `H.edgeSet = ∅`. `Compfiles.Imo1991P4`, 2 calls.

```lean
theorem notMem_edgeSet {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hfin : H.edgeFinset = ∅) : ∀ e : Sym2 V, e ∉ H.edgeSet := by
  intro e he
  exact Finset.notMem_empty e (hfin ▸ H.mem_edgeFinset.mpr he)
```

**Yes**. `TauCeti.Analysis.SpecialFunctions.Log.MulLog`, 2 calls.

```lean
theorem log_sub_log_le_div_sub_one {a u : ℝ} (hu : 0 < u) (ha : 0 < a) : log u - log a ≤ u / a -
    1 := by
  rw [← log_div hu.ne' ha.ne']
  exact log_le_sub_one_of_pos (div_pos hu ha)
```

**No**: the hypothesis `0 < 7 * m` should be `0 < m`. `Compfiles.Imo1976P3`, 5 calls.

```lean
theorem sq_le_pow_three_right {m : ℕ} (hc : 0 < 7 * m) : m ^ 2 ≤ m ^ 3 :=
  Nat.pow_le_pow_right (by lia : 0 < m) (by norm_num)
```

**No**: close. The statement follows a step of this proof closely. `Compfiles.Usa2017P4`, 2 calls.

```lean
theorem cdist_nb_le {m : ℕ} {c : Fin m → Bool} (r r' : Fin m) {used : Finset (Fin m)}
    (hne : (avail c used).Nonempty) : ∀ q ∈ avail c (insert (nb c used r) used), cdist r'
    (nb c used r') ≤ cdist r' q := by
  intro q hq
  rw [avail_insert] at hq
  exact nb_min c hne (Finset.mem_erase.mp hq).2
```

**No**: close. A small fact that is nearly `mul_pow_sub_one`. `Compfiles.UK2024R1P4`, 2 calls.

```lean
theorem two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
  rw [show n - 1 = (n - 2) + 1 by lia]; grind
```

**Yes**. `Compfiles.Imo2000P5`, 2 calls.

```lean
theorem Odd.two_pow_add_one_dvd_two_pow_mul_add_one (n : ℕ) {q : ℕ} (hq_odd' : Odd q) : (2 ^ n + 1)
    ∣ (2 ^ (n * q) + 1) := by
  simpa [pow_mul] using hq_odd'.nat_add_dvd_pow_add_pow (2 ^ n) 1
```

**Yes**: choosing one blue point leaves the other one available. `Compfiles.Usa2017P4`, 2 calls.

```lean
theorem nb_mem_avail_insert {m : ℕ} {c : Fin m → Bool} {r r' : Fin m} {used : Finset (Fin m)}
    (hcase : ¬nb c used r = nb c used r') (hd1 : nb c used r' ∈ avail c used) : nb c used r' ∈ avail
    c (insert (nb c used r) used) := by
  rw [avail_insert]
  exact Finset.mem_erase.mpr ⟨Ne.symm hcase, hd1⟩
```

**Yes**: the nearest available point is strictly nearer than the others. `Compfiles.Usa2017P4`, 2 calls.

```lean
theorem cdist_nb_lt {m : ℕ} {c : Fin m → Bool} (r : Fin m) {used : Finset (Fin m)}
    (hne : (avail c used).Nonempty) : ∀ q ∈ avail c used, q ≠ nb c used r → cdist r (nb c used r) <
    cdist r q := by
  intro q hq hqne
  exact lt_of_le_of_ne (nb_min c hne hq) (fun e => hqne (cdist_left_inj e).symm)
```

**Yes**. `TauCeti.Analysis.SpecialFunctions.Log.MulLog`, 2 calls.

```lean
theorem one_sub_div_le_log_sub_log {p q : ℝ} (hq : 0 < q) (hp : 0 < p) : 1 - q / p ≤ log p - log
    q := by
  rw [← log_div hp.ne' hq.ne']
  simpa [inv_div] using one_sub_inv_le_log_of_pos (div_pos hp hq)
```

**No**: one call of `mul_div_cancel₀`, for a sequence `a`. `Compfiles.Imo2010P6`, 2 calls.

```lean
theorem natCast_mul_div_natCast (a : ℕ+ → ℝ) (l : ℕ+) : l * (a l / (l : ℝ)) = a l :=
  mul_div_cancel₀ (a l) (by positivity)
```

**No**: one call of `mul_le_mul_of_nonneg_right`. `Compfiles.Imo1976P3`, 2 calls.

```lean
theorem natCast_add_one_mul_k_le {i j : ℕ} (h1 : ↑i + (1 : ℝ) ≤ ↑j) : ((i : ℝ) + 1) * k ≤ (j : ℝ) *
    k :=
  mul_le_mul_of_nonneg_right h1 k_pos.le
```

**Yes**. `Compfiles.Imo1976P3`, 2 calls.

```lean
theorem le_of_pow_three_lt (n : ℕ) {x c : ℕ} (hc2 : n ^ 3 < 2 * (c + 1) ^ 3)
    (h1 : 2 * x ^ 3 ≤ n ^ 3) : x ≤ c := by
  by_contra h'
  push Not at h'
  have g : (c + 1) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left h' 3
  nlinarith [h1, hc2, g]
```

**Yes**. `TauCeti.Analysis.SpecialFunctions.Hyperbolic`, 2 calls.

```lean
theorem tanh_mem_Ioo (a : ℝ) : tanh a ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨neg_one_lt_tanh a, tanh_lt_one a⟩
```

**Yes**. `Compfiles.Usa2017P4`, 2 calls.

```lean
theorem nonempty_avail {m : ℕ} {c : Fin m → Bool} {r : Fin m} {used : Finset (Fin m)}
    (hcard : 2 ≤ (avail c used).card) (hb1 : nb c used r ∈ avail c used) :
    (avail c (insert (nb c used r) used)).Nonempty := by
  rw [← Finset.card_pos, card_avail_insert c hb1]
  lia
```

**No**: the statement is good, but the proof is printed by Lean and hard to read. `Compfiles.Imo2026P5`, 2 calls.

```lean
theorem Imo2026P5.IsAdmissible.fdef_pos {f : PositiveReal → PositiveReal} (h : IsAdmissible f)
    (hz : ¬∃ b, fdef f b = 0) (x : PositiveReal) : 0 < fdef f x := by
  have hg : OfNat.ofNat 0 ≤ (f x).val - x.val := g_nonneg f h x
  have hne : fdef f x ≠ 0 := by simp_all
  exact Or.casesOn (eq_or_lt_of_le hg) (fun h0 => absurd (Eq.symm h0) hne) fun hpos => hpos
```

**No**: one call of `Nat.floor_le`. `Compfiles.Imo1976P3`, 2 calls.

```lean
theorem floor_le_div_k {y : ℝ} (hy : 0 ≤ y) : (⌊y / k⌋₊ : ℝ) ≤ y / k :=
  Nat.floor_le (div_nonneg hy k_pos.le)
```

**No**: one call of `Nat.floor_le`. `Compfiles.Imo1976P3`, 2 calls.

```lean
theorem floor_natCast_div_k_le (n : ℕ) : (⌊(n : ℝ) / k⌋₊ : ℝ) ≤ (n : ℝ) / k :=
  Nat.floor_le (div_nonneg (Nat.cast_nonneg _) k_pos.le)
```

**Yes**: two numbers with the same floor are less than 1 apart. `Compfiles.Imo1976P3`, 2 calls.

```lean
theorem div_k_lt_div_k_add_one {x y : ℝ} (h : ⌊x / k⌋₊ = ⌊y / k⌋₊) (hy : 0 ≤ y) : x / k < y / k +
    1 := by
  have e : x / k < ⌊x / k⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [h] at e
  have f : (⌊y / k⌋₊ : ℝ) ≤ y / k := Nat.floor_le (div_nonneg hy k_pos.le)
  linarith
```

## Second run

6 of 20 are worth having.

**No**: the hypothesis says that something is itself. It was `set S := … with hS` in the proof. `Compfiles.Imo2013P2`, 2 calls.

```lean
theorem card_red_union_blue {cfg : ColombianConfiguration}
    (hS : cfg.red ∪ cfg.blue = cfg.red ∪ cfg.blue) : (cfg.red ∪ cfg.blue).card = 4027 := by
  rw [hS, Finset.card_union_of_disjoint cfg.red_blue_disjoint,
    cfg.red_card, cfg.blue_card]
```

**No**: one call of `nlinarith`. `TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio`, 2 calls.

```lean
theorem sq_sub_one_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ s ^ 2 - 1 := by
  nlinarith
```

**Yes**. `Compfiles.Imo2017P6`, 2 calls.

```lean
theorem dvd_of_isCoprime (x₁ : ℤ) {y₁ : ℤ} (x₂ : ℤ) {y₂ : ℤ} (h₁ : IsCoprime x₁ y₁)
    (h : x₁ * y₂ = x₂ * y₁) : y₁ ∣ y₂ :=
  h₁.symm.dvd_of_dvd_mul_left ⟨x₂, by rw [mul_comm y₁ x₂]; exact h⟩
```

**Yes**. `Compfiles.Imo2017P6`, 2 calls.

```lean
theorem IsCoprime.dvd_of_mul_eq_mul {x₁ : ℤ} (y₁ : ℤ) {x₂ : ℤ} (y₂ : ℤ) (h₂ : IsCoprime x₂ y₂)
    (h : x₁ * y₂ = x₂ * y₁) : x₂ ∣ x₁ :=
  h₂.dvd_of_dvd_mul_left ⟨y₁, by rw [mul_comm y₂ x₁]; exact h⟩
```

**No**: close. True for every function, and stated for `fun p => (p.1 + 1, p.2)`. `Compfiles.Imo2011P4`, 2 calls.

```lean
theorem eq_map {lr pre : List (ℕ × Bool)} (hpm : pre <+: List.map (fun p => (p.1 + 1, p.2)) lr) :
    pre = (lr.take pre.length).map (fun p : ℕ × Bool ↦ (p.1 + 1, p.2)) := by
  have h1 := (List.prefix_iff_eq_take).mp hpm
  nth_rewrite 1 [h1]
  rw [← List.map_take]
```

**No**: close. It should say that a set with more than two elements is not covered by two. `Compfiles.Imo2013P2`, 2 calls.

```lean
theorem card_eq_ofNat_imp_forall_nonempty_red_union_blue_sdiff_pair {cfg : ColombianConfiguration}
    (hScard : (cfg.red ∪ cfg.blue).card = 4027) (r b' : Pt) :
    ((cfg.red ∪ cfg.blue) \ ({b', r} : Finset Pt)).Nonempty := by
  rw [← Finset.card_pos]
  have hd := Finset.le_card_sdiff ({b', r} : Finset Pt) (cfg.red ∪ cfg.blue)
  have hc2 : ({b', r} : Finset Pt).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_singleton])
  lia
```

**No**: two ways to write the same thing. `Compfiles.Imo1986P6`, 2 calls.

```lean
theorem getElem_eq {L : List (ℤ × ℤ)} {Q : ℤ × ℤ} {i : ℕ} (hi : i < L.length)
    (hQi : L.get ⟨i, hi⟩ = Q) : L[i]'hi = Q :=
  (List.get_eq_getElem (l := L) (i := ⟨i, hi⟩)).symm.trans hQi
```

**No**: the second hypothesis says that something is itself. `Compfiles.Usa1984P1`, 2 calls.

```lean
theorem isRoot_map {P : Polynomial ℝ} {x₁ : ℂ} (h₁ : (aeval x₁) P = 0)
    (hQdef : map (algebraMap ℝ ℂ) P = map (algebraMap ℝ ℂ) P) :
    (P.map (algebraMap ℝ ℂ) : ℂ[X]).IsRoot x₁ := by
  rw [Polynomial.IsRoot.def, hQdef, ← eval₂_eq_eval_map]
  exact h₁
```

**No**: nearly an instance of Mathlib. `TauCeti.Data.ZMod.PrincipalUnits`, 2 calls.

```lean
theorem Nat.Prime.neZero_pow {p : ℕ} (k : ℕ) (hp : Nat.Prime p) : NeZero (p ^ (k + 1)) :=
  ⟨pow_ne_zero _ hp.ne_zero⟩
```

**No**: close. Nearly one call of `Nat.mem_divisors`. `Compfiles.Usa2024P1`, 2 calls.

```lean
theorem mem_divisors_factorial_of_dvd_factorial (n : ℕ) :
    ∀ {d : ℕ}, d ∣ Nat.factorial n → d ∈ (Nat.factorial n).divisors :=
  fun hd => Nat.mem_divisors.mpr ⟨hd, Nat.factorial_ne_zero n⟩
```

**Yes**. `TauCeti.Data.Nat.ExactDivisor`, 2 calls.

```lean
theorem factorization_val_eq_zero_or {N : ℕ} (Q : ExactDivisor N) (p : ℕ) (hN : N ≠ 0) :
    Q.val.factorization p = 0 ∨ Q.val.factorization p = N.factorization p :=
  ((isExactDivisor_iff_factorization hN).mp Q.property).2 p
```

**Yes**: two integers that divide each other are equal up to sign. `Compfiles.Imo2017P6`, 2 calls.

```lean
theorem eq_or_eq_neg {x₁ x₂ : ℤ} (hdvd2 : x₂ ∣ x₁) (hdvd1 : x₁ ∣ x₂) : x₁ = x₂ ∨ x₁ = -x₂ := by
  have h12 : x₁.natAbs ∣ x₂.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd1
  have h21 : x₂.natAbs ∣ x₁.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd2
  exact Int.natAbs_eq_natAbs_iff.mp (Nat.dvd_antisymm h12 h21)
```

**Yes**. `TauCeti.Order.Northcott.Basic`, 2 calls.

```lean
theorem subset_normLE {ι : Type*} {N : ι → ℕ} {u : Finset ι} {x : ℝ} (hx : ↑(u.sup N) ≤ x)
    [Northcott N] : u ⊆ normLE N x :=
  fun i hi ↦
    mem_normLE N |>.mpr <| le_trans (by exact_mod_cast Finset.le_sup (f := N) hi) hx
```

**No**: one call of `linarith`. `Compfiles.Usa2013P4`, 3 calls.

```lean
theorem sub_one_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ x - 1 := by
  linarith
```

**No**: close. True for every finite set, and stated for `C.toFinset`. `Compfiles.Imo1986P6`, 2 calls.

```lean
theorem sum_filter_eq_toFinset_ite_mem_toFinset (fst : ℤ × ℤ → ℤ) (C : List (ℤ × ℤ))
    (ε' εC : ℤ × ℤ → ℤ) (x : ℤ) :
    (∑ p ∈ C.toFinset with fst p = x, if p ∈ C.toFinset then εC p else ε' p) = ∑ p ∈ C.toFinset with
      fst p = x, εC p := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  exact ite_eq_left hp.1
```

**No**: the same statement as the next one. The tool no longer writes it. `Compfiles.Imo2014P4`, 0 calls.

```lean
theorem angle_A (p : Imo2014q4Cfg → EuclideanSpace ℝ (Fin 2)) (cfg : Imo2014q4Cfg) :
    angle cfg.A cfg.B (p cfg) + angle cfg.B (p cfg) cfg.A + angle (p cfg) cfg.A cfg.B = Real.pi :=
  angle_add_angle_add_angle_eq_pi (p cfg) (B_ne_A cfg)
```

**No**: close. The point `p cfg` should be any point. `Compfiles.Imo2014P4`, 2 calls.

```lean
theorem angle_A_B_add_angle_B_A_add_angle_A_B (p : Imo2014q4Cfg → EuclideanSpace ℝ (Fin 2))
    (cfg : Imo2014q4Cfg) :
    angle cfg.A cfg.B (p cfg) + angle cfg.B (p cfg) cfg.A + angle (p cfg) cfg.A cfg.B = Real.pi :=
  angle_add_angle_add_angle_eq_pi (p cfg) (B_ne_A cfg)
```

**Yes**. `Compfiles.Imo2020P6`, 2 calls.

```lean
theorem norm_vsub_pos (V : Type*) {P : Type*} [MetricSpace P] [NormedAddCommGroup V]
    [NormedAddTorsor V P] {a b : P} (hab : a ≠ b) : 0 < ‖a -ᵥ b‖ := by
  rwa [norm_pos_iff, vsub_ne_zero]
```

**No**: one call of `positivity`, and a formula of this proof. `Compfiles.Usa2013P4`, 3 calls.

```lean
theorem zero_le_of_one_le {x y z : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) (hy : 1 ≤ y) :
    0 ≤ (1 + (x - 1)) * (1 + (1 + (y - 1)) * (1 + (z - 1))) := by
  positivity
```

**No**: close. Mathlib nearly has it. `Compfiles.Imo2014P4`, 2 calls.

```lean
theorem nonempty_coe_affineSpan_pair (A₁ A₂ : EuclideanSpace ℝ (Fin 2)) :
    (line[ℝ, A₁, A₂] : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  use A₁
  apply mem_affineSpan
  simp
```
