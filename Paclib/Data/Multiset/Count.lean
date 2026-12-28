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

open _root_.Multiset in
/-- If each element of `t` is related to at most one element of `s`, then counting, for each element of `s`, the elements of `t`
related to it counts every element of `t` once, except those that are related to none.
(Tau Ceti: `Multiset.sum_countP_add_countP_eq_card`) -/
theorem Multiset.sum_countP_add_countP_eq_card {α β : Type*} {r : α → β → Prop} [DecidableEq α] [∀ a, DecidablePred (r a)] {s : Multiset α} {t : Multiset β}
    (h : ∀ b ∈ t, ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') :
    ∑ a ∈ s.toFinset, t.countP (r a) + t.countP (fun b => ∀ a ∈ s, ¬r a b) = card t := by
  have h_of_mem {b : β} {a : α} (hb : ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') (ha : a ∈ s) (hab : r a b) :
      (∑ a ∈ s.toFinset, if r a b then 1 else 0) + (if ∀ a ∈ s, ¬r a b then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem a (mem_toFinset.2 ha) fun a' ha' hne => ite_eq_right fun hr => hne (hb a' (mem_toFinset.1 ha') a ha hr hab),
      ite_eq_left hab, ite_eq_right fun h => h a ha hab]
  have h_of_forall_not {b : β} (hb : ∀ a ∈ s, ¬r a b) :
      (∑ a ∈ s.toFinset, if r a b then 1 else 0) + (if ∀ a ∈ s, ¬r a b then 1 else 0) = 1 := by
    rw [Finset.sum_eq_zero fun a ha => ite_eq_right (hb a (mem_toFinset.1 ha)), ite_eq_left hb]
  have h_of_exists {b : β} (hb : ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') (hr : ∃ a ∈ s, r a b) :
      (∑ a ∈ s.toFinset, if r a b then 1 else 0) + (if ∀ a ∈ s, ¬r a b then 1 else 0) = 1 := by
    obtain ⟨a, ha, hab⟩ := hr
    exact h_of_mem hb ha hab
  have h_forall_not {b : β} (hr : ¬∃ a ∈ s, r a b) : ∀ a ∈ s, ¬r a b := fun a ha hab => hr ⟨a, ha, hab⟩
  have h_sum_add_ite {b : β} (hb : ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') :
      (∑ a ∈ s.toFinset, if r a b then 1 else 0) + (if ∀ a ∈ s, ¬r a b then 1 else 0) = 1 :=
    (em (∃ a ∈ s, r a b)).elim (h_of_exists hb) fun hr => h_of_forall_not (h_forall_not hr)
  have h_zero : ∑ a ∈ s.toFinset, (0 : Multiset β).countP (r a) + (0 : Multiset β).countP (fun b => ∀ a ∈ s, ¬r a b) = card (0 : Multiset β) := by
    simp
  have h_cons (b : β) (t : Multiset β)
      (ih : (∀ b ∈ t, ∀ a ∈ s, ∀ a' ∈ s, r a b → r a' b → a = a') →
        ∑ a ∈ s.toFinset, t.countP (r a) + t.countP (fun b => ∀ a ∈ s, ¬r a b) = card t)
      (h : ∀ b' ∈ b ::ₘ t, ∀ a ∈ s, ∀ a' ∈ s, r a b' → r a' b' → a = a') :
      ∑ a ∈ s.toFinset, (b ::ₘ t).countP (r a) + (b ::ₘ t).countP (fun b => ∀ a ∈ s, ¬r a b) = card (b ::ₘ t) := by
    simp only [countP_cons, Finset.sum_add_distrib, card_cons]
    rw [add_add_add_comm, ih fun b' hb' => h b' (mem_cons_of_mem hb'), h_sum_add_ite (h b (mem_cons_self b t))]
  show ∑ a ∈ s.toFinset, t.countP (r a) + t.countP (fun b => ∀ a ∈ s, ¬r a b) = card t
  induction t using Multiset.induction_on with
  | empty => exact h_zero
  | cons b t ih => exact h_cons b t ih h

end Paclib
