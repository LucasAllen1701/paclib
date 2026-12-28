/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Partition.Finpartition`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.parts_top`) -/
theorem Finpartition.parts_top {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]
    (ha : a ≠ ⊥) : (⊤ : Finpartition a).parts = {a} := by
  have h_singleton_subset_parts_top (b : α) (hb : Membership.mem (γ := Finset α) (parts (a := a) ⊤) b) : {a} ⊆ parts (a := a) ⊤ := by
    obtain rfl := Finset.mem_singleton.1 (parts_top_subset a hb)
    exact Finset.singleton_subset_iff.2 hb
  show (⊤ : Finpartition a).parts = {a}
  refine (parts_top_subset a).antisymm ?_
  obtain ⟨b, hb⟩ := parts_nonempty ⊤ ha
  exact h_singleton_subset_parts_top b hb

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.eq_top_of_mem_parts`) -/
theorem Finpartition.eq_top_of_mem_parts {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]
    {P : Finpartition a} (h : a ∈ P.parts) : P = ⊤ :=
  top_le_iff.1 fun _ hb => ⟨a, h, (Finset.mem_singleton.1 (parts_top_subset a hb)).le⟩

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.card_parts_eq_one_iff`) -/
theorem Finpartition.card_parts_eq_one_iff {α : Type*} [Lattice α] [OrderBot α] {a : α} [Decidable (a = ⊥)]
    {P : Finpartition a} (ha : a ≠ ⊥) : P.parts.card = 1 ↔ P = ⊤ := by
  have ex (b : α) (hb : P.parts = {b}) : b = a := by
    simpa [hb] using P.sup_parts
  have h_eq_top_of_parts_eq_singleton (b : α) (hb : P.parts = {b}) : P = ⊤ := by
    obtain rfl := ex b hb
    exact eq_top_of_mem_parts (by simp [hb])
  show P.parts.card = 1 ↔ P = ⊤
  refine ⟨fun h => ?_, fun h => by rw [h, parts_top ha, Finset.card_singleton]⟩
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h
  exact h_eq_top_of_parts_eq_singleton b hb

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.card_parts_inf_le_mul`) -/
theorem Finpartition.card_parts_inf_le {α : Type*} [DistribLattice α] [OrderBot α] [DecidableEq α]
    {a : α} (P Q : Finpartition a) :
    (P ⊓ Q).parts.card ≤ P.parts.card * Q.parts.card := by
  rw [Finpartition.parts_inf]
  exact Finset.card_erase_le.trans
    (Finset.card_image_le.trans_eq (Finset.card_product _ _))

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.bind_le`) -/
theorem Finpartition.bind_le {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α]
    {a : α} (P : Finpartition a) (Q : ∀ i ∈ P.parts, Finpartition i) : P.bind Q ≤ P := by
  intro b hb
  show ∃ c ∈ P.parts, b ≤ c
  obtain ⟨A, hA, hb⟩ := mem_bind.1 hb
  exact ⟨A, hA, (Q A hA).le hb⟩

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.bind_mono`) -/
theorem Finpartition.bind_mono {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α]
    {a : α} {P : Finpartition a} {Q Q' : ∀ i ∈ P.parts, Finpartition i}
    (h : ∀ i hi, Q i hi ≤ Q' i hi) : P.bind Q ≤ P.bind Q' := by
  intro b hb
  show ∃ c ∈ (P.bind Q').parts, b ≤ c
  obtain ⟨A, hA, hb⟩ := mem_bind.1 hb
  obtain ⟨c, hc, hbc⟩ := h A hA hb
  exact ⟨c, mem_bind.2 ⟨A, hA, hc⟩, hbc⟩

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.biUnion_filter_subset_eq_of_le`) -/
theorem Finpartition.biUnion_filter_subset_eq_of_le {ι : Type*} [DecidableEq ι] {s B : Finset ι}
    {P Q : Finpartition s} (hQP : Q ≤ P) (hB : B ∈ P.parts) :
    {C ∈ Q.parts | C ⊆ B}.biUnion id = B := by
  have h_mem_biUnion_of_subset (x : ι) (hx : x ∈ B) (C : Finset ι) (hC : C ∈ Q.parts) (hxC : x ∈ C) (B' : Finset ι) (hB' : B' ∈ P.parts)
      (hCB' : C ⊆ B') : x ∈ {C ∈ Q.parts | C ⊆ B}.biUnion id := by
    obtain rfl := P.eq_of_mem_parts hB' hB (hCB' hxC) hx
    exact Finset.mem_biUnion.2 ⟨C, Finset.mem_filter.2 ⟨hC, hCB'⟩, hxC⟩
  have h_mem_biUnion (x : ι) (hx : x ∈ B) (C : Finset ι) (hC : C ∈ Q.parts) (hxC : x ∈ C) : x ∈ {C ∈ Q.parts | C ⊆ B}.biUnion id := by
    obtain ⟨B', hB', hCB'⟩ := hQP hC
    exact h_mem_biUnion_of_subset x hx C hC hxC B' hB' hCB'
  show {C ∈ Q.parts | C ⊆ B}.biUnion id = B
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.2 fun C hC => (Finset.mem_filter.1 hC).2) fun x hx => ?_
  obtain ⟨C, hC, hxC⟩ := Q.exists_mem (P.le hB hx)
  exact h_mem_biUnion x hx C hC hxC

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.sum_sq_card_parts_le`) -/
theorem Finpartition.sum_parts_sq_card_le_mul_card {ι : Type*} [DecidableEq ι] {s : Finset ι} (P : Finpartition s)
    {m : ℕ} (hm : ∀ A ∈ P.parts, A.card ≤ m) :
    ∑ A ∈ P.parts, A.card ^ 2 ≤ m * s.card := by
  rw [← P.sum_card_parts, Finset.mul_sum]
  exact Finset.sum_le_sum fun A hA => by rw [sq]; exact Nat.mul_le_mul_right _ (hm A hA)

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.sum_apply_part_of_subset`) -/
theorem Finpartition.sum_apply_part_of_subset {α : Type*} [DecidableEq α] {s : Finset α} {M : Type*} [AddCommMonoid M] (P : Finpartition s)
    {t : Finset α} (ht : t ⊆ s) (f : Finset α → M) :
    ∑ x ∈ t, f (P.part x) = ∑ A ∈ P.parts, #(t ∩ A) • f A := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := P.part) (t := P.parts)
    fun x hx => P.part_mem.2 (ht hx)]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, and_congr_right_iff]
  exact fun _ => P.part_eq_iff_mem hA

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_mono`) -/
theorem Finpartition.part_mono {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s} (h : P ≤ Q) (a : α) : P.part a ⊆ Q.part a := by
  have h_part_mono (ha : a ∈ s) (C : Finset α) (hC : C ∈ Q.parts) (hPC : P.part a ⊆ C) : P.part a ⊆ Q.part a := by
    rw [Q.part_eq_of_mem hC (hPC (P.mem_part_self.2 ha))]
    exact hPC
  have h_of_mem (ha : a ∈ s) : P.part a ⊆ Q.part a := by
    obtain ⟨C, hC, hPC⟩ := h (P.part_mem.2 ha)
    exact h_part_mono ha C hC hPC
  have h_of_notMem (ha : a ∉ s) : P.part a ⊆ Q.part a := by
    simp [P.part_eq_empty.2 ha]
  show P.part a ⊆ Q.part a
  by_cases ha : a ∈ s
  · exact h_of_mem ha
  · exact h_of_notMem ha

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_top`) -/
theorem Finpartition.part_top {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) : (⊤ : Finpartition s).part a = s :=
  part_eq_of_mem _ (by simp [parts_top (Finset.ne_empty_of_mem ha)]) ha

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.mem_part_comm`) -/
theorem Finpartition.mem_part_comm {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} {a b : α} : b ∈ P.part a ↔ a ∈ P.part b := by
  simp only [mem_part_iff_exists, and_comm]

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_injective`) -/
theorem Finpartition.part_injective {α : Type*} [DecidableEq α] {s : Finset α} : Function.Injective (part : Finpartition s → α → Finset α) := by
  have h_mem_parts_of_mem (P Q : Finpartition s) (h : P.part = Q.part) (B : Finset α) (hB : B ∈ P.parts) (a : α) (ha : a ∈ B) : B ∈ Q.parts := by
    rw [← P.part_eq_of_mem hB ha, h]
    exact Q.part_mem.2 (P.le hB ha)
  have h_mem_parts {P Q : Finpartition s} (h : P.part = Q.part) {B : Finset α} (hB : B ∈ P.parts) :
      B ∈ Q.parts := by
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
    exact h_mem_parts_of_mem P Q h B hB a ha
  show Function.Injective (part : Finpartition s → α → Finset α)
  exact fun P Q h => Finpartition.ext <| Finset.ext fun B => ⟨h_mem_parts h, h_mem_parts h.symm⟩

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.ext_of_part`) -/
theorem Finpartition.ext_of_part {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s} (h : ∀ a ∈ s, P.part a = Q.part a) : P = Q :=
  part_injective <| funext fun a => by
    have h_of_notMem (ha : a ∉ s) : P.part a = Q.part a := by
      rw [P.part_eq_empty.2 ha, Q.part_eq_empty.2 ha]
    show P.part a = Q.part a
    by_cases ha : a ∈ s
    · exact h a ha
    · exact h_of_notMem ha

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.le_iff_forall_part_subset`) -/
theorem Finpartition.le_iff_forall_part_subset {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s} : P ≤ Q ↔ ∀ a, P.part a ⊆ Q.part a := by
  refine ⟨part_mono, fun h B hB => ?_⟩
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
  exact ⟨Q.part a, Q.part_mem.2 (P.le hB ha), P.part_eq_of_mem hB ha ▸ h a⟩

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_inf`) -/
theorem Finpartition.part_inf {α : Type*} [DecidableEq α] {s : Finset α} (P Q : Finpartition s) (a : α) : (P ⊓ Q).part a = P.part a ∩ Q.part a := by
  have h_of_mem (ha : a ∈ s) : (P ⊓ Q).part a = P.part a ∩ Q.part a := by
    refine part_eq_of_mem _ ?_ (mem_inter.2 ⟨P.mem_part ha, Q.mem_part ha⟩)
    rw [parts_inf, mem_erase]
    exact ⟨ne_empty_of_mem (mem_inter.2 ⟨P.mem_part ha, Q.mem_part ha⟩),
      mem_image.2 ⟨(P.part a, Q.part a), mem_product.2 ⟨P.part_mem.2 ha, Q.part_mem.2 ha⟩, rfl⟩⟩
  have h_of_notMem (ha : a ∉ s) : (P ⊓ Q).part a = P.part a ∩ Q.part a := by
    simp [(P ⊓ Q).part_eq_empty.2 ha, P.part_eq_empty.2 ha]
  show (P ⊓ Q).part a = P.part a ∩ Q.part a
  by_cases ha : a ∈ s
  · exact h_of_mem ha
  · exact h_of_notMem ha

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_bot`) -/
theorem Finpartition.part_bot {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) : (⊥ : Finpartition s).part a = {a} :=
  part_eq_of_mem _ (mem_bot_iff.2 ⟨a, ha, rfl⟩) (mem_singleton_self a)

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.eq_bot_iff_forall_card_eq_one`) -/
theorem Finpartition.eq_bot_iff_forall_card_eq_one {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} : P = ⊥ ↔ ∀ B ∈ P.parts, #B = 1 := by
  have h_card_eq_one : P = ⊥ → ∀ B ∈ P.parts, #B = 1 := by
    rintro rfl B hB
    obtain ⟨i, -, rfl⟩ := mem_bot_iff.1 hB
    exact card_singleton i
  have h_exists_subset (h : ∀ B ∈ P.parts, #B = 1) (B : Finset α) (hB : B ∈ P.parts) :
      ∃ C ∈ (⊥ : Finpartition s).parts, B ⊆ C := by
    obtain ⟨i, rfl⟩ := card_eq_one.1 (h B hB)
    exact ⟨{i}, mem_bot_iff.2 ⟨i, P.le hB (mem_singleton_self i), rfl⟩, le_rfl⟩
  show P = ⊥ ↔ ∀ B ∈ P.parts, #B = 1
  refine ⟨?_, fun h => le_bot_iff.1 fun B hB => ?_⟩
  · exact h_card_eq_one
  · exact h_exists_subset h B hB

open _root_.Finset _root_.Finpartition in
/-- A set with exactly one element in each part has as many elements as there are parts.
(Tau Ceti: `Finpartition.card_filter_eq_card_parts`) -/
theorem Finpartition.card_filter_eq_card_parts {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} {p : α → Prop} [DecidablePred p]
    (h : ∀ B ∈ P.parts, ∃! x, x ∈ B ∧ p x) : #{x ∈ s | p x} = #P.parts := by
  have h_eq_of_part_eq : ∀ a₁ ∈ {x ∈ s | p x}, ∀ a₂ ∈ {x ∈ s | p x}, P.part a₁ = P.part a₂ → a₁ = a₂ := by
    intro x hx y hy hxy
    obtain ⟨hxs, hpx⟩ := mem_filter.1 hx
    obtain ⟨hys, hpy⟩ := mem_filter.1 hy
    exact (h _ (P.part_mem.2 hxs)).unique ⟨P.mem_part_self.2 hxs, hpx⟩
      ⟨hxy ▸ P.mem_part_self.2 hys, hpy⟩
  have h_exists_part_eq : ∀ b ∈ P.parts, ∃ a, ∃ (_ : a ∈ {x ∈ s | p x}), P.part a = b := by
    intro B hB
    obtain ⟨x, ⟨hxB, hpx⟩, -⟩ := h B hB
    exact ⟨x, mem_filter.2 ⟨P.le hB hxB, hpx⟩, P.part_eq_of_mem hB hxB⟩
  show #{x ∈ s | p x} = #P.parts
  refine card_bij (fun x _ => P.part x) (fun x hx => P.part_mem.2 (mem_filter.1 hx).1) ?_ ?_
  · exact h_eq_of_part_eq
  · exact h_exists_part_eq

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_restrict`) -/
theorem Finpartition.part_restrict {α : Type*} [DecidableEq α] {s : Finset α} {t : Finset α} (P : Finpartition s) (hts : t ≤ s) {a : α} (ha : a ∈ t) :
    (P.restrict hts).part a = P.part a ∩ t := by
  have hat : a ∈ P.part a ∩ t := mem_inter.2 ⟨P.mem_part_self.2 (hts ha), ha⟩
  show (P.restrict hts).part a = P.part a ∩ t
  refine part_eq_of_mem _ ?_ hat
  rw [parts_restrict, mem_erase]
  exact ⟨ne_empty_of_mem hat, mem_image_of_mem _ (P.part_mem.2 (hts ha))⟩

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.part_bind`) -/
theorem Finpartition.part_bind {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} {Q : ∀ i ∈ P.parts, Finpartition i} {B : Finset α} (hB : B ∈ P.parts) {a : α}
    (ha : a ∈ B) : (P.bind Q).part a = (Q B hB).part a :=
  part_eq_of_mem _ (mem_bind.2 ⟨B, hB, (Q B hB).part_mem.2 ha⟩) ((Q B hB).mem_part_self.2 ha)

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.restrict_bind`) -/
theorem Finpartition.restrict_bind {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} {Q : ∀ i ∈ P.parts, Finpartition i} {B : Finset α} (hB : B ∈ P.parts) :
    (P.bind Q).restrict (P.le hB) = Q B hB :=
  ext_of_part fun a ha => by
    rw [part_restrict _ _ ha, part_bind hB ha, inter_eq_left.2 ((Q B hB).part_subset a)]

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.bind_restrict`) -/
theorem Finpartition.bind_restrict {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s} (h : Q ≤ P) : (P.bind fun _ hB => Q.restrict (P.le hB)) = Q :=
  ext_of_part fun a ha => by
    rw [part_bind (P.part_mem.2 ha) (P.mem_part_self.2 ha),
      part_restrict _ _ (P.mem_part_self.2 ha), inter_eq_left.2 (part_mono h a)]

open _root_.Finset _root_.Finpartition in
/-- A refinement with at most as many parts is the partition itself. (Tau Ceti: `Finpartition.eq_of_le_of_card_parts_le`) -/
theorem Finpartition.eq_of_le_of_card_parts_le_card_parts {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s} (h : Q ≤ P)
    (hc : #Q.parts ≤ #P.parts) : Q = P := by
  have h_exists : ∀ B ∈ Q.parts, ∃ A ∈ P.parts, B ⊆ A := fun B hB => h hB
  have h_eq (f : Finset α → Finset α) (hf : ∀ B ∈ Q.parts, f B ∈ P.parts) (hBf : ∀ B ∈ Q.parts, B ⊆ f B) {A B : Finset α}
      (hA : A ∈ P.parts) (hB : B ∈ Q.parts) (hBA : B ⊆ A) : f B = A := by
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    exact P.eq_of_mem_parts (hf B hB) hA (hBf B hB hx) (hBA hx)
  have h_surjOn (f : Finset α → Finset α) (hf : ∀ B ∈ Q.parts, f B ∈ P.parts) (hBf : ∀ B ∈ Q.parts, B ⊆ f B) :
      Set.SurjOn f Q.parts P.parts :=
    fun A hA => by
      obtain ⟨B, hB, hBA⟩ := exists_le_of_le (fun B hB => ⟨f B, hf B hB, hBf B hB⟩ : Q ≤ P) hA
      exact ⟨B, hB, h_eq f hf hBf hA hB hBA⟩
  have h_injOn (f : Finset α → Finset α) (hf : ∀ B ∈ Q.parts, f B ∈ P.parts) (hBf : ∀ B ∈ Q.parts, B ⊆ f B) :
      Set.InjOn f Q.parts :=
    injOn_of_surjOn_of_card_le f (hf) (h_surjOn f hf hBf) hc
  have h_subset (f : Finset α → Finset α) (hf : ∀ B ∈ Q.parts, f B ∈ P.parts) (hBf : ∀ B ∈ Q.parts, B ⊆ f B) {B : Finset α}
      (hB : B ∈ Q.parts) : f B ⊆ B :=
    fun x hx => by
      obtain ⟨C, hC, hxC⟩ := Q.exists_mem (P.le (hf B hB) hx)
      exact h_injOn f hf hBf hC hB (P.eq_of_mem_parts (hf C hC) (hf B hB) (hBf C hC hxC) hx) ▸ hxC
  have h_of_mem_parts_of_subset (f : Finset α → Finset α) (hf : ∀ B ∈ Q.parts, f B ∈ P.parts) (hBf : ∀ B ∈ Q.parts, B ⊆ f B) : Q = P := by
    refine le_antisymm (fun B hB => ⟨f B, hf B hB, hBf B hB⟩) fun A hA => ?_
    obtain ⟨B, hB, rfl⟩ := h_surjOn f hf hBf hA
    exact ⟨B, hB, h_subset f hf hBf hB⟩
  show Q = P
  choose! f hf hBf using h_exists
  exact h_of_mem_parts_of_subset f hf hBf

open _root_.Finset _root_.Finpartition in
/-- (Tau Ceti: `Finpartition.prod_parts_bind`) -/
@[to_additive Paclib.Finpartition.sum_parts_bind /-- (Tau Ceti: `Finpartition.sum_parts_bind`) -/]
theorem Finpartition.prod_parts_bind {α M : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α] [CommMonoid M]
    {a : α} (P : Finpartition a) (Q : ∀ i ∈ P.parts, Finpartition i) (g : α → M) :
    ∏ b ∈ (P.bind Q).parts, g b = ∏ A ∈ P.parts.attach, ∏ b ∈ (Q A.1 A.2).parts, g b := by
  refine prod_biUnion fun A _ B _ hAB => disjoint_left.2 fun b hbA hbB => ?_
  exact (Q A.1 A.2).ne_bot hbA (disjoint_self.1 ((P.disjoint A.2 B.2 (Subtype.val_injective.ne hAB)).mono ((Q A.1 A.2).le hbA) ((Q B.1 B.2).le hbB)))

/-- (Tau Ceti: `Finpartition.mem_part_of_part_eq_part`) -/
theorem Finpartition.mem_part_of_part_eq_part {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} {a b : α} (ha : a ∈ s) (h : P.part a = P.part b) :
    b ∈ P.part a := by
  have h_mem : b ∈ s := P.part_nonempty.1 (h ▸ P.part_nonempty.2 ha)
  show b ∈ P.part a
  exact h ▸ P.mem_part h_mem

end Paclib
