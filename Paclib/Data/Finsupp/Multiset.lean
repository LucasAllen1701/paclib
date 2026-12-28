/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Finsupp.Multiset`.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem Multiset.toFinsupp_erase {α : Type*} [DecidableEq α] (s : Multiset α) (a : α) :
    Multiset.toFinsupp (s.erase a) = Multiset.toFinsupp s - Finsupp.single a 1 := by
  have h_count_erase : ∀ b, (s.erase a).count b = s.count b - Finsupp.single a 1 b := fun b => by
    rcases eq_or_ne b a with rfl | h <;> simp_all [Multiset.count_erase_of_ne, eq_comm]
  show Multiset.toFinsupp (s.erase a) = Multiset.toFinsupp s - Finsupp.single a 1
  exact Finsupp.ext h_count_erase

open _root_.Finsupp in
/-- Adding `single a 1` adds one copy of `a` to the multiset.
(Tau Ceti: `Finsupp.toMultiset_add_single_one`) -/
theorem Finsupp.toMultiset_add_single_one {α : Type*} (e : α →₀ ℕ) (a : α) :
    toMultiset (e + single a 1) = a ::ₘ toMultiset e := by
  simp [toMultiset_add, add_comm]

open _root_.Finsupp in
/-- The multiset of a sum of `single (p i) 1` is the image of `p`.
(Tau Ceti: `Finsupp.toMultiset_sum_single_one`) -/
theorem Finsupp.toMultiset_sum_single_one {α ι : Type*} (s : Finset ι) (p : ι → α) :
    toMultiset (∑ i ∈ s, single (p i) 1) = s.val.map p := by
  simpa [toMultiset_sum, one_nsmul, Finset.sum_map_val] using
    Multiset.sum_map_singleton (s.val.map p)

open _root_.Finsupp in
/-- The sums of `n` functions `single a 1` are the functions of total `n`.
(Tau Ceti: `Finsupp.exists_sum_single_eq_iff`) -/
theorem Finsupp.exists_sum_single_eq_iff {α : Type*} {n : ℕ} (l : α →₀ ℕ) :
    (∃ f : Fin n → α, ∑ t, single (f t) 1 = l) ↔ (l.sum fun _ k => k) = n := by
  classical
  have h_sum (f : Fin n → α) : ((∑ t, single (f t) 1).sum fun x k => k) = n := by
    rw [← sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp
  have h_mp : (∃ (f : Fin n → α), ∑ t : Fin n, single (f t) 1 = l) → (l.sum fun x k => k) = n := by
    rintro ⟨f, rfl⟩
    exact h_sum f
  have h_length (hl : (l.sum fun x k => k) = n) : (toMultiset l).toList.length = n := by
    rw [Multiset.length_toList, card_toMultiset]
    exact hl
  have h_mpr (hl : (l.sum fun x k => k) = n) : ∃ (f : Fin n → α), ∑ t : Fin n, single (f t) 1 = l := by
    refine ⟨fun t => (toMultiset l).toList.get (Fin.cast (h_length hl).symm t),
      Function.LeftInverse.injective toMultiset_toFinsupp ?_⟩
    rw [toMultiset_sum_single_one, Fin.univ_val_map,
      ← List.ofFn_congr (h_length hl) (toMultiset l).toList.get, List.ofFn_get, Multiset.coe_toList]
  show (∃ f : Fin n → α, ∑ t, single (f t) 1 = l) ↔ (l.sum fun _ k => k) = n
  refine ⟨?_, fun hl => ?_⟩
  · exact h_mp
  · exact h_mpr hl

open _root_.Multiset in
/-- The function that counts `k` copies of `i`.
(Tau Ceti: `Multiset.toFinsupp_replicate`) -/
theorem Multiset.toFinsupp_replicate {α : Type*} [DecidableEq α] (k : ℕ) (i : α) :
    toFinsupp (replicate k i) = Finsupp.single i k := by
  ext a
  rw [toFinsupp_apply, count_replicate, Finsupp.single_apply]

end Paclib
