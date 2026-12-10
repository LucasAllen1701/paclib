/-!
# Toy corpus: shared sub-proofs

Proofs that use the same sub-proof more than once, so that the common-subexpression step of the
`have`/`show` normal form (SPEC §5.3, M1a) has something to share. Core Lean only.
-/

namespace Toy.Shared

variable {p q r : Prop}

theorem and_self_swap (h : p ∧ q) : (q ∧ p) ∧ (q ∧ p) :=
  ⟨⟨h.2, h.1⟩, ⟨h.2, h.1⟩⟩
theorem and_triple (hp : p) (hq : q) : (p ∧ q) ∧ (p ∧ q) ∧ (p ∧ q) :=
  ⟨⟨hp, hq⟩, ⟨hp, hq⟩, ⟨hp, hq⟩⟩
theorem imp_twice (hpq : p → q) (hqr : q → r) (hp : p) : r ∧ r :=
  ⟨hqr (hpq hp), hqr (hpq hp)⟩
theorem or_both (hpq : p → q) (h : p ∨ p) : q ∧ q :=
  ⟨h.elim (fun hp => hpq hp) (fun hp => hpq hp), h.elim (fun hp => hpq hp) (fun hp => hpq hp)⟩
theorem under_binder (hpq : p → q) (hqr : q → r) : p → r ∧ r :=
  fun hp => ⟨hqr (hpq hp), hqr (hpq hp)⟩
theorem hoist_out (hq : q) (hqr : q → r) : p → (r ∧ p) ∧ r :=
  fun hp => ⟨⟨hqr hq, hp⟩, hqr hq⟩
theorem add_comm_twice (a b : Nat) : a + b = b + a ∧ b + a = a + b :=
  ⟨Nat.add_comm a b, (Nat.add_comm a b).symm⟩
theorem trans_shared {a b c : Nat} (h₁ : a = b) (h₂ : b = c) : a = c ∧ c = a :=
  ⟨h₁.trans h₂, (h₁.trans h₂).symm⟩
theorem le_shared {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c ∧ a ≤ c + 1 :=
  ⟨Nat.le_trans h₁ h₂, Nat.le_succ_of_le (Nat.le_trans h₁ h₂)⟩
theorem iff_shared (h : p ↔ q) (hp : p) : q ∧ (q ∨ r) :=
  ⟨h.mp hp, Or.inl (h.mp hp)⟩

end Toy.Shared
