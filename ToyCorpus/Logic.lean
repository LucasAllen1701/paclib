/-!
# Toy corpus: propositional and first-order logic

Hand-written, deliberately repetitive proofs (SPEC §6, toy corpus). Many proofs share the same
skeletons (`And.intro`, `Or.elim`, `fun h => _`, `Exists.intro`), so compression should find
them. Core Lean only, no Mathlib.
-/

namespace Toy.Logic

variable {p q r s : Prop}

theorem and_swap' (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
theorem and_swap_iff : p ∧ q ↔ q ∧ p := ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
theorem or_swap' (h : p ∨ q) : q ∨ p := h.elim (fun hp => Or.inr hp) (fun hq => Or.inl hq)
theorem or_swap_iff : p ∨ q ↔ q ∨ p :=
  ⟨fun h => h.elim (fun hp => Or.inr hp) (fun hq => Or.inl hq),
   fun h => h.elim (fun hq => Or.inr hq) (fun hp => Or.inl hp)⟩
theorem and_assoc' : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  ⟨fun h => ⟨h.1.1, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
theorem or_assoc' : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  ⟨fun h => h.elim (fun hpq => hpq.elim (fun hp => Or.inl hp) (fun hq => Or.inr (Or.inl hq)))
      (fun hr => Or.inr (Or.inr hr)),
   fun h => h.elim (fun hp => Or.inl (Or.inl hp))
      (fun hqr => hqr.elim (fun hq => Or.inl (Or.inr hq)) (fun hr => Or.inr hr))⟩
theorem imp_trans' (hpq : p → q) (hqr : q → r) : p → r := fun hp => hqr (hpq hp)
theorem imp_trans3 (hpq : p → q) (hqr : q → r) (hrs : r → s) : p → s :=
  fun hp => hrs (hqr (hpq hp))
theorem and_imp_left (hpq : p → q) : p ∧ r → q ∧ r := fun h => ⟨hpq h.1, h.2⟩
theorem and_imp_right (hqr : q → r) : p ∧ q → p ∧ r := fun h => ⟨h.1, hqr h.2⟩
theorem or_imp_left (hpq : p → q) : p ∨ r → q ∨ r :=
  fun h => h.elim (fun hp => Or.inl (hpq hp)) (fun hr => Or.inr hr)
theorem or_imp_right (hqr : q → r) : p ∨ q → p ∨ r :=
  fun h => h.elim (fun hp => Or.inl hp) (fun hq => Or.inr (hqr hq))
theorem and_or_left' : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  ⟨fun h => h.2.elim (fun hq => Or.inl ⟨h.1, hq⟩) (fun hr => Or.inr ⟨h.1, hr⟩),
   fun h => h.elim (fun hpq => ⟨hpq.1, Or.inl hpq.2⟩) (fun hpr => ⟨hpr.1, Or.inr hpr.2⟩)⟩
theorem or_and_left' : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  ⟨fun h => h.elim (fun hp => ⟨Or.inl hp, Or.inl hp⟩) (fun hqr => ⟨Or.inr hqr.1, Or.inr hqr.2⟩),
   fun h => h.1.elim (fun hp => Or.inl hp)
      (fun hq => h.2.elim (fun hp => Or.inl hp) (fun hr => Or.inr ⟨hq, hr⟩))⟩
theorem not_or_of_not_and_not (hp : ¬p) (hq : ¬q) : ¬(p ∨ q) :=
  fun h => h.elim (fun h1 => hp h1) (fun h2 => hq h2)
theorem not_and_of_not_left (hp : ¬p) : ¬(p ∧ q) := fun h => hp h.1
theorem not_and_of_not_right (hq : ¬q) : ¬(p ∧ q) := fun h => hq h.2
theorem contrapositive (hpq : p → q) : ¬q → ¬p := fun hnq hp => hnq (hpq hp)
theorem not_not_intro' (hp : p) : ¬¬p := fun hnp => hnp hp
theorem iff_trans' (h1 : p ↔ q) (h2 : q ↔ r) : p ↔ r :=
  ⟨fun hp => h2.1 (h1.1 hp), fun hr => h1.2 (h2.2 hr)⟩
theorem iff_symm' (h : p ↔ q) : q ↔ p := ⟨h.2, h.1⟩
theorem and_congr_left' (h : p ↔ q) : p ∧ r ↔ q ∧ r :=
  ⟨fun hpr => ⟨h.1 hpr.1, hpr.2⟩, fun hqr => ⟨h.2 hqr.1, hqr.2⟩⟩
theorem and_congr_right' (h : q ↔ r) : p ∧ q ↔ p ∧ r :=
  ⟨fun hpq => ⟨hpq.1, h.1 hpq.2⟩, fun hpr => ⟨hpr.1, h.2 hpr.2⟩⟩
theorem or_congr_left' (h : p ↔ q) : p ∨ r ↔ q ∨ r :=
  ⟨fun h' => h'.elim (fun hp => Or.inl (h.1 hp)) (fun hr => Or.inr hr),
   fun h' => h'.elim (fun hq => Or.inl (h.2 hq)) (fun hr => Or.inr hr)⟩
theorem or_congr_right' (h : q ↔ r) : p ∨ q ↔ p ∨ r :=
  ⟨fun h' => h'.elim (fun hp => Or.inl hp) (fun hq => Or.inr (h.1 hq)),
   fun h' => h'.elim (fun hp => Or.inl hp) (fun hr => Or.inr (h.2 hr))⟩
theorem and_self_iff' : p ∧ p ↔ p := ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
theorem or_self_iff' : p ∨ p ↔ p := ⟨fun h => h.elim id id, fun h => Or.inl h⟩
theorem curry' : (p ∧ q → r) ↔ (p → q → r) :=
  ⟨fun h hp hq => h ⟨hp, hq⟩, fun h hpq => h hpq.1 hpq.2⟩
theorem or_imp' : (p ∨ q → r) ↔ (p → r) ∧ (q → r) :=
  ⟨fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩,
   fun h hpq => hpq.elim h.1 h.2⟩

theorem and_swap_tac (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩
theorem or_swap_tac (h : p ∨ q) : q ∨ p := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq
theorem imp_trans_tac (hpq : p → q) (hqr : q → r) : p → r := by
  intro hp
  exact hqr (hpq hp)
theorem and_assoc_tac : (p ∧ q) ∧ r → p ∧ (q ∧ r) := by
  intro ⟨⟨hp, hq⟩, hr⟩
  exact ⟨hp, hq, hr⟩
theorem contrapositive_tac (hpq : p → q) : ¬q → ¬p := by
  intro hnq hp
  exact hnq (hpq hp)

section Quantifiers

variable {α : Type} {P Q : α → Prop}

theorem forall_and_left' (h : ∀ x, P x ∧ Q x) : ∀ x, P x := fun x => (h x).1
theorem forall_and_right' (h : ∀ x, P x ∧ Q x) : ∀ x, Q x := fun x => (h x).2
theorem forall_and_iff' : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) :=
  ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun h x => ⟨h.1 x, h.2 x⟩⟩
theorem exists_or_iff' : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) :=
  ⟨fun ⟨x, hx⟩ => hx.elim (fun hp => Or.inl ⟨x, hp⟩) (fun hq => Or.inr ⟨x, hq⟩),
   fun h => h.elim (fun ⟨x, hp⟩ => ⟨x, Or.inl hp⟩) (fun ⟨x, hq⟩ => ⟨x, Or.inr hq⟩)⟩
theorem exists_and_left' (h : ∃ x, P x ∧ Q x) : ∃ x, P x := let ⟨x, hx⟩ := h; ⟨x, hx.1⟩
theorem exists_and_right' (h : ∃ x, P x ∧ Q x) : ∃ x, Q x := let ⟨x, hx⟩ := h; ⟨x, hx.2⟩
theorem exists_imp_exists' (hPQ : ∀ x, P x → Q x) (h : ∃ x, P x) : ∃ x, Q x :=
  let ⟨x, hx⟩ := h; ⟨x, hPQ x hx⟩
theorem forall_imp_forall' (hPQ : ∀ x, P x → Q x) (h : ∀ x, P x) : ∀ x, Q x :=
  fun x => hPQ x (h x)
theorem not_exists_of_forall_not' (h : ∀ x, ¬P x) : ¬∃ x, P x := fun ⟨x, hx⟩ => h x hx
theorem forall_not_of_not_exists' (h : ¬∃ x, P x) : ∀ x, ¬P x := fun x hx => h ⟨x, hx⟩

end Quantifiers

end Toy.Logic
