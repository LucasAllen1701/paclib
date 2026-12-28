/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Multiset.Count`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Multiset in
/-- (Tau Ceti: `Multiset.countP_le_eq_count_add_countP_lt`, there for `ℕ`) -/
theorem Multiset.countP_le_eq_count_add_countP_lt {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
    (s : Multiset α) (a : α) : s.countP (· ≤ a) = s.count a + s.countP (· < a) := by
  have h_countP_le_zero : countP (fun x => x ≤ a) 0 = count a 0 + countP (fun x => x < a) 0 := by
    simp
  have h_add_ite_self (b : α) (s : Multiset α) :
      (count b s + countP (fun x => x < b) s + if b ≤ b then 1 else 0) =
        (count b s + if b = b then 1 else 0) + (countP (fun x => x < b) s + if b < b then 1 else 0) := by
    simp [add_right_comm]
  have h_add_ite_of_ne (b : α) (s : Multiset α) (hb : b ≠ a) :
      (count a s + countP (fun x => x < a) s + if b ≤ a then 1 else 0) =
        (count a s + if a = b then 1 else 0) + (countP (fun x => x < a) s + if b < a then 1 else 0) := by
    simp [hb.symm, hb.le_iff_lt, add_assoc]
  have h_countP_le_cons (b : α) (s : Multiset α) (ih : countP (fun x => x ≤ a) s = count a s + countP (fun x => x < a) s) :
      countP (fun x => x ≤ a) (b ::ₘ s) = count a (b ::ₘ s) + countP (fun x => x < a) (b ::ₘ s) := by
    simp only [countP_cons, count_cons, ih]
    rcases eq_or_ne b a with rfl | hb
    · exact h_add_ite_self b s
    · exact h_add_ite_of_ne b s hb
  show countP (fun x => x ≤ a) s = count a s + countP (fun x => x < a) s
  induction s using Multiset.induction_on with
  | empty => exact h_countP_le_zero
  | cons b s ih => exact h_countP_le_cons b s ih

open _root_.Multiset in
/-- A multiset is determined by how many of its elements are at most `a`, for each `a`.
(Tau Ceti: `Multiset.ext_countP_le`, there for `ℕ`) -/
theorem Multiset.eq_of_countP_le_eq_countP_le {α : Type*} [LinearOrder α] {s t : Multiset α}
    (h : ∀ a, s.countP (· ≤ a) = t.countP (· ≤ a)) : s = t := by
  have h_eq_zero {u : Multiset α} {a : α} (hu : ∀ x ∈ u, ¬x < a) : u.countP (· < a) = 0 := countP_eq_zero.2 hu
  have hba (a b : α) (hb : b ∈ {x ∈ (s + t).toFinset | x < a}) : b < a := (Finset.mem_filter.1 hb).2
  have h_countP_lt_eq (a b : α) (hb : b ∈ {x ∈ (s + t).toFinset | x < a}) (hmax : ∀ x' ∈ {x ∈ (s + t).toFinset | x < a}, id x' ≤ id b)
      {u : Multiset α} (hu : u ≤ s + t) : u.countP (· < a) = u.countP (· ≤ b) :=
    countP_congr rfl fun x hx => propext
      ⟨fun hxa => hmax x (Finset.mem_filter.2 ⟨mem_toFinset.2 (mem_of_le hu hx), hxa⟩), fun hxb => hxb.trans_lt (hba a b hb)⟩
  have h_countP_lt_of_exists_mem_add_lt (a : α) (ha : ∃ x ∈ s + t, x < a) : s.countP (· < a) = t.countP (· < a) := by
    obtain ⟨b, hb, hmax⟩ := ((s + t).toFinset.filter (· < a)).exists_max_image id
      (by obtain ⟨x, hx, hxa⟩ := ha; exact ⟨x, by simpa [hxa] using hx⟩)
    rw [h_countP_lt_eq a b hb hmax (le_add_right s t), h_countP_lt_eq a b hb hmax (le_add_left t s), h]
  have ha' (a : α) (ha : ¬∃ x ∈ s + t, x < a) : ∀ x ∈ s + t, a ≤ x := by
    simpa using ha
  have h_countP_lt_eq_countP_lt (a : α) (ha : ¬∃ x ∈ s + t, x < a) : s.countP (· < a) = t.countP (· < a) := by
    rw [h_eq_zero fun x hx => (ha' a ha x (mem_add.2 (.inl hx))).not_gt, h_eq_zero fun x hx =>
      (ha' a ha x (mem_add.2 (.inr hx))).not_gt]
  have h_countP_lt (a : α) : s.countP (· < a) = t.countP (· < a) := by
    by_cases ha : ∃ x ∈ s + t, x < a
    · exact h_countP_lt_of_exists_mem_add_lt a ha
    · exact h_countP_lt_eq_countP_lt a ha
  have h_countP_le (a : α) : countP (fun x => x ≤ a) s = countP (fun x => x ≤ a) t := h a
  have h_count_add_countP_lt (a : α) (this : countP (fun x => x ≤ a) s = countP (fun x => x ≤ a) t) :
      count a s + countP (fun x => x < a) t = count a t + countP (fun x => x < a) t := by
    rwa [Multiset.countP_le_eq_count_add_countP_lt, Multiset.countP_le_eq_count_add_countP_lt, h_countP_lt] at this
  have h_count_congr (a : α) (this : countP (fun x => x ≤ a) s = countP (fun x => x ≤ a) t) : count a s = count a t :=
    Nat.add_right_cancel (h_count_add_countP_lt a this)
  show s = t
  ext a
  exact h_count_congr a (h_countP_le a)

end Paclib
