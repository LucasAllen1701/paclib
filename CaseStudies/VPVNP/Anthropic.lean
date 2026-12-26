/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Circuits in Anthropic's proof of VP ≠ VNP

An excerpt of [anthropics/formal-math](https://github.com/anthropics/formal-math) at commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`, copied for the generalization tools
(docs/generalize.md): `Statement.Computes` from `vp-vnp/Statement.lean`, `Nc.IsStep` and `Nc.Computes`
from `vp-vnp/Nc/LowDegree.lean`, and the four theorems on `Nc.Computes` from
`vp-vnp/Nc/Final/CClasses.lean`. Changes: only these declarations are kept, and the imports are
smaller. Statements and proofs are as written there.
-/

-- the lemma names are those of Mathlib at `0df444a`
set_option linter.deprecated false

universe u

namespace Statement

open MvPolynomial

/-- `f` has an arithmetic circuit with at most `s` gates: a list of `s` polynomials contains `f`, and each of
them is a variable, a constant, or the sum or product of two earlier ones (possibly the same one). Variables and
constants count as gates. -/
def Computes {R : Type u} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

end Statement

namespace Nc

section Circuits

variable {F : Type*} [CommSemiring F] {σ : Type*}

/-- Entry `k` of the list `l` is a variable, a constant, or the sum or product of two earlier entries. -/
def IsStep (l : ℕ → MvPolynomial σ F) (k : ℕ) : Prop :=
  (∃ i : σ, l k = MvPolynomial.X i) ∨ (∃ a : F, l k = MvPolynomial.C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

/-- `p` is computed by an arithmetic circuit with `s` gates (inputs and constants count as gates). -/
def Computes (p : MvPolynomial σ F) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial σ F, (∀ k < s, IsStep l k) ∧ ∃ k < s, l k = p

end Circuits

section Size

variable {F : Type*} [CommSemiring F] {X Y : Type*}

theorem Computes.mono {p : MvPolynomial X F} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, a, ha, rfl⟩ := h
  refine ⟨fun k => if k < s then l k else MvPolynomial.C 0, fun k hk => ?_, a, by omega, if_pos ha⟩
  by_cases h : k < s
  · have e : ∀ i < k, (if i < s then l i else MvPolynomial.C 0) = l i := fun i hi => if_pos (by omega)
    rcases hl k h with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
    · exact Or.inl ⟨i, by simp only [h, if_true, h1]⟩
    · exact Or.inr (Or.inl ⟨c, by simp only [h, if_true, h1]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simp only [h, if_true, h1, show i < s by omega, show j < s by omega]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simp only [h, if_true, h1, show i < s by omega, show j < s by omega]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp only [h, if_false]⟩)

/-- Circuits over a larger ring. -/
theorem Computes.map {K : Type*} [CommSemiring K] (φ : F →+* K) {p : MvPolynomial X F} {s : ℕ}
    (h : Computes p s) : Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, a, ha, rfl⟩ := h
  refine ⟨fun k => MvPolynomial.map φ (l k), fun k hk => ?_, a, ha, rfl⟩
  rcases hl k hk with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
  · exact Or.inl ⟨i, by simp [h1]⟩
  · exact Or.inr (Or.inl ⟨φ c, by simp [h1]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h1]⟩))

/-- Circuits with renamed variables. -/
theorem Computes.rename (f : X → Y) {p : MvPolynomial X F} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.rename f p) s := by
  obtain ⟨l, hl, a, ha, rfl⟩ := h
  refine ⟨fun k => MvPolynomial.rename f (l k), fun k hk => ?_, a, ha, rfl⟩
  rcases hl k hk with ⟨i, h1⟩ | ⟨c, h1⟩ | ⟨i, hi, j, hj, h1⟩ | ⟨i, hi, j, hj, h1⟩
  · exact Or.inl ⟨f i, by simp [h1]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [h1]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [h1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [h1]⟩))

/-- Two circuits side by side, and one more gate. -/
theorem Computes.join {p q r : MvPolynomial X F} {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (hr : r = p + q ∨ r = p * q) : Computes r (s + t + 1) := by
  obtain ⟨l, hl, a, ha, rfl⟩ := hp
  obtain ⟨l', hl', b, hb, rfl⟩ := hq
  let L : ℕ → MvPolynomial X F := fun k => if k < s then l k else if k < s + t then l' (k - s) else r
  have L1 : ∀ k < s, L k = l k := fun k hk => if_pos hk
  have L2 : ∀ k < t, L (s + k) = l' k := fun k hk => by
    simp only [L]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have L3 : L (s + t) = r := by
    simp only [L]
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨L, fun k hk => ?_, s + t, by omega, L3⟩
  rcases lt_or_ge k s with h | h
  · unfold IsStep
    rw [L1 k h]
    rcases hl k h with e | e | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [L1 i (by omega), L1 j (by omega), e]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [L1 i (by omega), L1 j (by omega), e]⟩))
  · rcases lt_or_ge k (s + t) with h' | h'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hk' : k < t := by omega
      unfold IsStep
      rw [L2 k hk']
      rcases hl' k hk' with e | e | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl ⟨s + i, by omega, s + j, by omega, by
          rw [L2 i (by omega), L2 j (by omega), e]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s + i, by omega, s + j, by omega, by
          rw [L2 i (by omega), L2 j (by omega), e]⟩))
    · obtain rfl : k = s + t := by omega
      unfold IsStep
      rw [L3]
      rcases hr with hr | hr
      · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s + b, by omega, by rw [L1 a ha, L2 b hb, hr]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s + b, by omega, by rw [L1 a ha, L2 b hb, hr]⟩))

end Size

end Nc
