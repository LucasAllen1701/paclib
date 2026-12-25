import Mathlib.Tactic

/-! Staged by the antiunifier (A4, scripts/au/a4/cross.py): shared lemmas whose statements mention only Mathlib and Lean. Not part of paclib until reviewed. -/

namespace Paclib

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem le_and_le : ∀ {a₁ b₁ b₂ : ℝ}, b₂ ∈ Set.Icc a₁ b₁ → a₁ ≤ b₂ ∧ b₂ ≤ b₁ := by
  intro a₁ b₁ a₂
  intro h₂
  simpa [Set.mem_Icc] using h₂

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_and_lt : ∀ {a₁ b₁ b₂ : ℝ}, b₂ ∈ Set.Ioo a₁ b₁ → a₁ < b₂ ∧ b₂ < b₁ := by
  intro a₁ b₁ b₂
  intro this
  simpa [Set.mem_Ioo] using this

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem false_of_eq_of_le_and_lt : ∀ {b₁ a₂ b₂ : ℝ}, b₁ = b₂ → a₂ ≤ b₁ ∧ b₁ < b₂ → False := by
  intro b₁ a₂ b₂
  intro hb this
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_Ioc_of_lt : ∀ {a₂ b₂ : ℝ}, a₂ < b₂ → b₂ ∈ Set.Ioc a₂ b₂ := by
  intro a₂ b₂ ha₂b₂
  exact ⟨ha₂b₂, le_refl b₂⟩

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem le_and_lt : ∀ {b₁ a₂ b₂ : ℝ}, b₁ ∈ Set.Ico a₂ b₂ → a₂ ≤ b₁ ∧ b₁ < b₂ := by
  intro b₁ a₂ b₂
  intro this
  simpa [Set.mem_Ico] using this

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem false_of_false_of_le_and_lt_of_eq_of_mem_Ico : ∀ {b₁ a₂ b₂ : ℝ}, (b₁ = b₂ → a₂ ≤ b₁ ∧ b₁ < b₂ → False) → (b₁ ∈ Set.Ico a₂ b₂ → a₂ ≤ b₁ ∧ b₁ < b₂) → b₁ = b₂ → b₁ ∈ Set.Ico a₂ b₂ → False := by
  intro b₁ a₂ b₂ s this'_1
  intro hb this
  exact (s hb (this'_1 this))

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_Icc_of_le : ∀ {a₂ b₂ : ℝ}, a₂ ≤ b₂ → a₂ ∈ Set.Icc a₂ b₂ := by
  intro a₁ b₁ ha₁b₁
  simp [Set.mem_Icc, ha₁b₁]

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_of_le : ∀ {a₂ b₂ : ℝ}, a₂ ≤ b₂ → b₂ ∈ Set.Icc a₂ b₂ := by
  intro a₁ b₁ ha₁b₁
  simp [Set.mem_Icc, ha₁b₁]

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem le_and : ∀ {b₁ a₂ b₂ : ℝ}, b₁ ∈ Set.Icc a₂ b₂ → a₂ ≤ b₁ ∧ b₁ ≤ b₂ := by
  intro a₁ a₂ b₂
  intro h₁
  simpa [Set.mem_Icc] using h₁

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem neg_le_and_le : ∀ {f : ℝ → ℝ} (M x : ℝ), |f x| ≤ M → -M ≤ f x ∧ f x ≤ M := by
  intro f M
  intro x h_abs
  rwa [abs_le] at h_abs

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_ne_zero : ∀ (n : ℕ), (2 : ℝ) ^ n ≠ (0 : ℝ) := by
  intro k
  positivity

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_zpow_pos : ∀ {n : ℤ}, (0 : ℝ) < (2 : ℝ) ^ n := by
  intro n
  exact zpow_pos (by norm_num) n

/-- Found by the antiunifier (A4: the same statement up to renaming, in 3 files). -/
theorem div_two_pos : ∀ (ε : ℝ), 0 < ε → 0 < ε / 2 := by
  intro ε hε
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem lt_sub_imp_eq_sub_sub_div_two_imp_pos : ∀ {t : ℝ} (a b : ℝ), let δ := (b - a - t) / 2; t < b - a → δ = (b - a - t) / 2 → 0 < δ := by
  intro t a b δ h_t_lt hδ_def
  linarith

/-- Found by the antiunifier (A4: the same statement up to renaming, in 2 files). -/
theorem zero_lt : ∀ (n : ℕ), (0 : ℝ) < (2 : ℝ) ^ n := by
  intro n
  positivity

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_add_one : ∀ (n : ℕ), (2 : ℝ) ^ (n + (1 : ℕ)) = (2 : ℝ) * (2 : ℝ) ^ n := by
  intro k
  ring

open IsClosed in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem div_two_pow_add_one_nonneg : ∀ (ε' : ℝ), 0 < ε' → ∀ (n : ℕ), 0 ≤ ε' / 2 ^ (n + 1) := by
  intro ε' hε'_pos
  exact fun n => by positivity

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_add_one_pos : ∀ (k : ℕ), (0 : ℝ) < (2 : ℝ) ^ (k + (1 : ℕ)) := by
  intro k
  positivity

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_Ico_zero_one_of_lt_one_of_mem_Icc_zero_one : ∀ ⦃y : ℝ⦄, y < 1 → y ∈ Set.Icc 0 1 → y ∈ Set.Ico 0 1 := by
  intro x hx_lt_one hx
  exact ⟨hx.1, hx_lt_one⟩

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_add_one_mul : ∀ {x : ℝ} (k : ℕ), 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by
  intro x k
  ring

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_mul_nonneg : ∀ {y : ℝ}, y ∈ Set.Ico 0 1 → ∀ (n : ℕ), 0 ≤ 2 ^ n * y := by
  intro x hx
  intro n
  exact mul_nonneg (by positivity) hx.1

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_mul_nonneg_of_mem_Ico_zero_one : ∀ {x : ℝ} (k : ℕ), x ∈ Set.Ico 0 1 → 0 ≤ 2 ^ k * x := by
  intro x k hx
  exact mul_nonneg (by positivity) hx.1

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem mem_Icc_zero_one : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 : ℝ) := by
  exact ⟨le_refl 0, by norm_num⟩

/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem two_pow_add_one_nonneg : ∀ (k : ℕ), (0 : ℝ) < (2 : ℝ) ^ (k + (1 : ℕ)) → (0 : ℝ) ≤ (2 : ℝ) ^ (k + (1 : ℕ)) := by
  intro k
  intro h2k1_pos
  exact le_of_lt h2k1_pos

open EReal in
/-- Found by the antiunifier (A4: the same statement up to renaming). -/
theorem neg_nonneg_of_neg : ∀ c < (0 : ℝ), (0 : ℝ) ≤ -c := by
  intro c hc
  exact neg_nonneg.mpr (le_of_lt hc)

end Paclib
