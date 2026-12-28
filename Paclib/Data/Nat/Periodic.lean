/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Nat.Periodic`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- A sequence with period `p` from `N` on is determined by its values at `N`, …, `N + p - 1`.
(Tau Ceti: `Nat.apply_eq_apply_add_sub_mod`) -/
theorem Nat.apply_eq_apply_add_sub_mod {α : Type*} {a : ℕ → α} {N p : ℕ}
    (h : ∀ n, N ≤ n → a (n + p) = a n) {n : ℕ} (hn : N ≤ n) : a n = a (N + (n - N) % p) := by
  have hper : Function.Periodic (fun m => a (N + m)) p := fun m =>
    (congrArg a (Nat.add_assoc N m p).symm).trans (h _ (Nat.le_add_right N m))
  show a n = a (N + (n - N) % p)
  simpa [Nat.add_sub_cancel' hn] using (hper.map_mod_nat (n - N)).symm

/-- A function with period `p` on an interval takes the same value at two points of it that agree modulo `p`.
(Tau Ceti: `Nat.apply_eq_of_modEq_of_period_on_Icc`) -/
theorem Nat.apply_eq_of_modEq_of_period_on_Icc {α : Type*} {f : ℕ → α} {p l r a b : ℕ}
    (h : ∀ t, l ≤ t → t + p ≤ r → f (t + p) = f t)
    (ha : a ∈ Set.Icc l r) (hb : b ∈ Set.Icc l r) (hab : a ≡ b [MOD p]) :
    f a = f b := by
  have h_zero (a : ℕ) : a + p * 0 ≤ r → f (a + p * 0) = f a := by
    simp
  have h_succ (a : ℕ) (hal : l ≤ a) (k : ℕ) (ih : a + p * k ≤ r → f (a + p * k) = f a) : a + p * (k + 1) ≤ r → f (a + p * (k + 1)) = f a := by
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact fun hk => (h _ (by omega) hk).trans (ih (by omega))
  have h_apply_add_mul (a : ℕ) (hal : l ≤ a) (k : ℕ) : a + p * k ≤ r → f (a + p * k) = f a := by
    induction k with
    | zero => exact h_zero a
    | succ k ih => exact h_succ a hal k ih
  have h_of_le (a b : ℕ) (hal : l ≤ a) (hbr : b ≤ r) (hle : a ≤ b) (hab : a ≡ b [MOD p]) : f a = f b := by
    obtain ⟨k, rfl⟩ := (Nat.modEq_iff_exists_eq_add hle).1 hab
    exact (h_apply_add_mul a hal k hbr).symm
  have h_of_ge (hle : b ≤ a) : f a = f b := (h_of_le b a hb.1 ha.2 hle hab.symm).symm
  show f a = f b
  rcases le_total a b with hle | hle
  · exact h_of_le a b ha.1 hb.2 hle hab
  · exact h_of_ge hle

/-- If two intervals overlap in at least `p + q` points, a period `p` on the first and a period `q` on the second give the period `p` on both together.
(Tau Ceti: `Nat.period_on_Icc_min_max`) -/
theorem Nat.period_on_Icc_min_max {α : Type*} {f : ℕ → α} {p q l r L R : ℕ}
    (hq : 0 < q)
    (h₁ : ∀ t, l ≤ t → t + p ≤ r → f (t + p) = f t)
    (h₂ : ∀ t, L ≤ t → t + q ≤ R → f (t + q) = f t)
    (hoverlap : p + q ≤ (Finset.Icc (max l L) (min r R)).card) :
    ∀ t, min l L ≤ t → t + p ≤ max r R → f (t + p) = f t := by
  have hoverlap' : p + q ≤ min r R + 1 - max l L := by
    rwa [Nat.card_Icc] at hoverlap
  have ht₂ (t : ℕ) (ht : min l L ≤ t) (htp : t + p ≤ max r R) (hfirst : ¬(l ≤ t ∧ t + p ≤ r)) : L ≤ t ∧ t + p ≤ R := by
    omega
  have hmem (t : ℕ) : t % q ∈ (Finset.Ico (max l L) (max l L + q)).image (· % q) := by
    rw [Nat.image_Ico_mod]
    exact Finset.mem_range.mpr (Nat.mod_lt t hq)
  have hyr (y : ℕ) (hyq : y < max l L + q) : y + p ≤ min r R := by
    omega
  have hty (t y : ℕ) (hyt : y % q = t % q) : t ≡ y [MOD q] := hyt.symm
  have h_add_eq (t : ℕ) (ht₂ : L ≤ t ∧ t + p ≤ R) (y : ℕ) (hyt : y % q = t % q) (hyl : max l L ≤ y) (hyr : y + p ≤ min r R) :
      f (t + p) = f t := by
    calc
      f (t + p) = f (y + p) := apply_eq_of_modEq_of_period_on_Icc h₂
        (by constructor <;> omega) (by constructor <;> omega) ((hty t y hyt).add_right p)
      _ = f y := h₁ y (by omega) (by omega)
      _ = f t := apply_eq_of_modEq_of_period_on_Icc h₂
        (by constructor <;> omega) (by constructor <;> omega) (hty t y hyt).symm
  have h_add_of_le_and_add_le (t : ℕ) (ht₂ : L ≤ t ∧ t + p ≤ R) : f (t + p) = f t := by
    obtain ⟨y, hy, hyt⟩ := Finset.mem_image.mp (hmem t)
    obtain ⟨hyl, hyq⟩ := Finset.mem_Ico.mp hy
    exact h_add_eq t ht₂ y hyt hyl (hyr y hyq)
  have h_of_not_first (t : ℕ) (ht : min l L ≤ t) (htp : t + p ≤ max r R) (hfirst : ¬(l ≤ t ∧ t + p ≤ r)) : f (t + p) = f t :=
    h_add_of_le_and_add_le t (ht₂ t ht htp hfirst)
  show ∀ (t : ℕ), min l L ≤ t → t + p ≤ max r R → f (t + p) = f t
  intro t ht htp
  by_cases hfirst : l ≤ t ∧ t + p ≤ r
  · exact h₁ t hfirst.1 hfirst.2
  · exact h_of_not_first t ht htp hfirst

end Paclib
