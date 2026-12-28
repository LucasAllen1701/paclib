/-!
Examples for `scripts/patterns/test.py`: pairs of proofs with the same shape, written differently. Core Lean only.
-/

namespace PatternExamples

variable {a b c : Nat} {p q r : Prop}

theorem pair_term (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem pair_tactic (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

theorem pair_refine (hp : p) (hq : q) : p ∧ q := by
  refine ⟨?_, ?_⟩
  · exact hp
  · exact hq

theorem pair_fields (hp : p) (hq : q) : p ∧ q where
  left := hp
  right := hq

theorem triple (hp : p) (hq : q) (hr : r) : p ∧ q ∧ r := ⟨hp, hq, hr⟩

theorem iff_term (f : p → q) (g : q → p) : p ↔ q := ⟨fun h => f h, g⟩

theorem fun_tactic (f : p → q → r) : p → q → r := by
  intro hp hq
  exact f hp hq

theorem fun_term (f : p → q → r) : p → q → r := fun hp hq => f hp hq

theorem trans_dot (h : a = b) (h' : b = c) : a = c := h.trans h'

theorem trans_const (h : a = b) (h' : b = c) : a = c := Eq.trans h h'

theorem trans_symm (h : a = b) (h' : c = b) : a = c := h.trans h'.symm

theorem parts (h : p ∧ (q ∧ r)) : r ∧ p := ⟨h.2.2, h.1⟩

theorem witness (h : a = 0) : ∃ n, n = 0 ∧ p ∨ n = a := ⟨a, .inr rfl⟩

theorem cases_or (h : p ∨ q) (f : p → r) (g : q → r) : r := by
  rcases h with h | h
  · exact f h
  · exact g h

theorem steps (h : a = b) (h' : c = b) : a + 0 = c := by
  have h1 : a = c := h.trans h'.symm
  have h2 (n : Nat) : n + 0 = n := by
    simp
  show a + 0 = c
  rw [h2]
  exact h1

theorem ind (f : Nat → Nat) (h0 : f 0 = 0) (hs : ∀ n, f n = n → f (n + 1) = n + 1) (n : Nat) : f n = n := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n ih

theorem split_term [Decidable p] (f : p → r) (g : ¬p → r) : r := if h : p then f h else g h

theorem split_tactic (f : p → r) (g : ¬p → r) : r := by
  by_cases h : p
  · exact f h
  · exact g h

theorem mp_apply (h : p ↔ q) (hp : p) : q := h.1 hp

theorem subst_term (h : a = b) (h' : b < c) : a < c := h ▸ h'

theorem object (h : ∀ n : Nat, 0 < n → a < n) : a < 5 := h 5 (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by omega))

end PatternExamples
