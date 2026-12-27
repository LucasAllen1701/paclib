/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Ching-Tsun Chou.
-/
import Mathlib.Computability.Language
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Computability.Language`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Language in
/-- (CSLib: `eq_zero_or_one_ofIsEmpty`) -/
theorem Language.eq_zero_or_one {α : Type*} [IsEmpty α] (l : Language α) : l = 0 ∨ l = 1 := by
  have h_mem_iff (x : List α) : x ∈ l ↔ [] ∈ l := by rw [Subsingleton.elim x []]
  show l = 0 ∨ l = 1
  exact (em ([] ∈ l)).symm.imp (fun h => _root_.Language.ext fun x => iff_of_false (mt (h_mem_iff x).1 h) (Language.notMem_zero x))
    fun h => _root_.Language.ext fun x => iff_of_true ((h_mem_iff x).2 h) (Subsingleton.elim x [])

/-- (CSLib: `reverse_sub`) -/
theorem Language.reverse_sub {α : Type*} (l m : Language α) : (l - m).reverse = l.reverse - m.reverse := by
  ext x; simp [Language.mem_sub]

/-- (CSLib: `sub_one_mul`) -/
theorem Language.sub_one_mul_self {α : Type*} (l : Language α) : (l - 1) * l = l * l - 1 := by
  have h_mp (x : List α) (h : x ∈ (l - 1) * l) : x ∈ l * l - 1 := by
    obtain ⟨u, ⟨hu, hu'⟩, v, hv, rfl⟩ := h
    exact ⟨⟨u, hu, v, hv, rfl⟩, fun h => hu' (List.append_eq_nil_iff.1 h).1⟩
  have h_mpr (x : List α) (h : x ∈ l * l - 1) : x ∈ (l - 1) * l := by
    obtain ⟨⟨u, hu, v, hv, rfl⟩, h_ne⟩ := h
    exact (eq_or_ne u []).elim (fun h_nil => ⟨v, ⟨hv, fun h' => h_ne (List.append_eq_nil_iff.2 ⟨h_nil, h'⟩)⟩, [], h_nil ▸ hu, by simp [h_nil]⟩)
      fun h_nil => ⟨u, ⟨hu, h_nil⟩, v, hv, rfl⟩
  show (l - 1) * l = l * l - 1
  exact _root_.Language.ext fun x => ⟨h_mp x, h_mpr x⟩

/-- (CSLib: `mul_sub_one`) -/
theorem Language.self_mul_sub_one {α : Type*} (l : Language α) : l * (l - 1) = l * l - 1 :=
  Language.reverse_injective (by
    rw [Language.reverse_mul, Language.reverse_sub, Language.reverse_sub, Language.reverse_one, Language.reverse_mul,
      Language.sub_one_mul_self])

open scoped Computability in
/-- (CSLib: `sub_one_kstar`) -/
theorem Language.sub_one_kstar {α : Type*} (l : Language α) : (l - 1)∗ = l∗ := by
  have h_mem_sub_one (x : List α) : x ∈ l - 1 ↔ x ∈ l ∧ x ≠ [] := Iff.rfl
  show (l - 1)∗ = l∗
  exact _root_.Language.ext fun x => by
    simp only [Language.mem_kstar_iff_exists_nonempty, h_mem_sub_one]; grind

open scoped Computability in
/-- (CSLib: `kstar_sub_one`) -/
theorem Language.kstar_sub_one {α : Type*} (l : Language α) : l∗ - 1 = (l - 1) * l∗ := by
  have h_nil_notMem : [] ∉ (l - 1) * l∗ := fun ⟨u, ⟨_, hu⟩, v, _, h⟩ => hu (List.append_eq_nil_iff.1 h).1
  have h_kstar : l∗ = 1 + (l - 1) * l∗ := by
    conv_lhs => rw [← Language.sub_one_kstar, ← Language.one_add_self_mul_kstar_eq_kstar, Language.sub_one_kstar]
  show l∗ - 1 = (l - 1) * l∗
  exact _root_.Language.ext fun x => by
    conv_lhs => rw [h_kstar]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun h' => h_nil_notMem (h' ▸ h)⟩⟩

open scoped Computability in
/-- (CSLib: `kstar_iff_mul_add`) -/
theorem Language.eq_kstar_iff {α : Type*} {l m : Language α} : m = l∗ ↔ m = (l - 1) * m + 1 := by
  rw [Language.self_eq_mul_add_iff (fun h : [] ∈ l - 1 => h.2 rfl), mul_one, Language.sub_one_kstar]

open scoped Computability in
/-- Arden's lemma on the right. (CSLib: `self_eq_add_mul_iff`) -/
theorem Language.self_eq_self_mul_add_iff {α : Type*} {l m n : Language α} (hm : [] ∉ m) : l = l * m + n ↔ l = n * m∗ := by
  rw [← Language.reverse_injective.eq_iff, ← Language.reverse_injective.eq_iff (a := l)]
  simp only [Language.reverse_add, Language.reverse_mul, Language.reverse_kstar]
  exact Language.self_eq_mul_add_iff (by simpa using hm)

end Paclib
