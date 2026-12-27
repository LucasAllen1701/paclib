/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Algebra.BigOperators.GroupWithZero.Action`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `double_sum_eq_two_mul_sym2_sum`, there for `ℕ`) -/
theorem Fintype.sum_sum_eq_two_nsmul_sum_sym2 {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M] {f : α → α → M}
    (hf : ∀ a b, f a b = f b a) (hf' : ∀ a, f a a = 0) : ∑ a, ∑ b, f a b = 2 • ∑ z : Sym2 α, Sym2.lift ⟨f, hf⟩ z := by
  have h_filter (a b : α) : ({p | s(p.1, p.2) = s(a, b)} : Finset (α × α)) = {(a, b), (b, a)} :=
    Finset.ext fun p => by simp [Prod.ext_iff]
  have h_sum_self (a : α) : ∑ p ∈ ({(a, a), (a, a)} : Finset (α × α)), f p.1 p.2 = 2 • f a a := by
    simp [hf']
  have h_sum_of_ne {a b : α} (hab : a ≠ b) : ∑ p ∈ ({(a, b), (b, a)} : Finset (α × α)), f p.1 p.2 = 2 • f a b := by
    simp [Finset.sum_pair, hab, two_nsmul, hf b a]
  have h_sum_pair (a b : α) : ∑ p ∈ ({(a, b), (b, a)} : Finset (α × α)), f p.1 p.2 = 2 • f a b :=
    (eq_or_ne a b).elim (fun h => h ▸ h_sum_self a) h_sum_of_ne
  have h_fiber (z : Sym2 α) : ∑ p : α × α with s(p.1, p.2) = z, f p.1 p.2 = 2 • Sym2.lift ⟨f, hf⟩ z :=
    z.ind fun a b => (congrArg (∑ p ∈ ·, f p.1 p.2) (h_filter a b)).trans (h_sum_pair a b)
  have h_sum_prod : ∑ a, ∑ b, f a b = ∑ p : α × α, f p.1 p.2 := (Fintype.sum_prod_type' f).symm
  have h_sum_fiber : ∑ p : α × α, f p.1 p.2 = ∑ z : Sym2 α, ∑ p : α × α with s(p.1, p.2) = z, f p.1 p.2 :=
    (Finset.sum_fiberwise _ _ _).symm
  show ∑ a, ∑ b, f a b = 2 • ∑ z : Sym2 α, Sym2.lift ⟨f, hf⟩ z
  rw [h_sum_prod, h_sum_fiber, Finset.smul_sum, Finset.sum_congr rfl fun z _ => h_fiber z]

end Paclib
