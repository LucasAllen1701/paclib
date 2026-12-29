/-! Small declarations for `scripts/english/test.py`. What each one says in English is in that file. Core Lean only. -/

namespace EnglishExamples

variable {α β : Type} {p q r : Prop}

/-- Has no phrase, so its name stays in Lean. -/
def twice (n : Nat) : Nat := n + n

/-- A definition by cases. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

structure Box where
  size : Nat
  pos : 0 < size

inductive Small : Nat → Prop
  | zero : Small 0
  | one : Small 1

theorem for_all (f : Nat → Nat) (hf : ∀ n, f n ≤ n) (m : Nat) : f m ≤ m := hf m

theorem exists_gt (n : Nat) : ∃ m, n < m := ⟨n + 1, Nat.lt_succ_self n⟩

theorem not_both (h : ¬(p ∧ q)) (hp : p) : ¬q := fun hq => h ⟨hp, hq⟩

theorem order (a b : Nat) (h : a < b) (h' : b ≠ 5) : ¬b ≤ a ∧ 5 ≠ b := ⟨Nat.not_le_of_lt h, h'.symm⟩

theorem composed (f : α → β) (hf : Function.Injective f) (g : β → α) (hg : Function.Injective g) : Function.Injective (g ∘ f) :=
  fun _ _ h => hf (hg h)

theorem unknown (n : Nat) : twice n = 2 * n := by
  unfold twice
  omega

/-- H-form: steps, `show`, and the proof of the goal from the steps. -/
theorem steps (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c ∧ 0 ≤ a := by
  have h_trans : a ≤ c := Nat.le_trans hab hbc
  have h_zero (n : Nat) : 0 ≤ n := by
    exact Nat.zero_le n
  show a ≤ c ∧ 0 ≤ a
  exact ⟨h_trans, h_zero a⟩

theorem cases_or (h : p ∨ q) (hp : p → r) (hq : q → r) : r := by
  rcases h with h | h
  · exact hp h
  · exact hq h

theorem witness (h : ∃ n : Nat, 5 < n ∧ n < 7) : ∃ n : Nat, n < 7 := by
  obtain ⟨m, hm, hm'⟩ := h
  exact ⟨m, hm'⟩

theorem by_induction (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, ih]

/-- `cases` makes two natural numbers without a name. -/
inductive Tree
  | leaf : Tree
  | node : Tree → Tree → Tree

def Tree.size : Tree → Nat
  | leaf => 1
  | node a b => a.size + b.size

theorem same_names (t : Tree) : 0 < t.size := by
  induction t with
  | leaf => exact Nat.one_pos
  | node _ _ h _ => exact Nat.add_pos_left h _

theorem chain (a b c : Nat) (h : a = b) (h' : b < c) : a < c := by
  calc a = b := h
    _ < c := h'

theorem contradiction (n : Nat) (h : ¬0 < n) : n = 0 := by
  refine Classical.byContradiction fun hn => ?_
  exact hn (Nat.eq_zero_of_not_pos h)

theorem both_ways (a b : Nat) : a = b ↔ b = a := by
  constructor
  · intro h
    exact h.symm
  · intro h
    exact h.symm

/-- `omega` finds the facts itself. The proof that it makes shows which ones it used, and `c ≤ d` is not one of them. -/
theorem finds (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) : a < b + 2 ∧ c ≤ d := by
  have h_lt : a < b + 1 := by omega
  have h_lt' : a < b + 2 := by omega
  show a < b + 2 ∧ c ≤ d
  exact ⟨h_lt', hcd⟩

/-- The proof does not write `h`, but the English needs a name for it. -/
theorem not_written (p : Nat → Prop) (h : ∀ n, 5 < n → p n ∧ p (n + 1)) : ∀ n, 5 < n → p n ∧ p (n + 1) := by
  assumption

/-- `rfl` replaces `l'` everywhere. The English has to say by what. -/
theorem replaced (l l' : List Nat) (h : ∃ t, l ++ t = l') : l.length ≤ l'.length := by
  obtain ⟨t, rfl⟩ := h
  rw [List.length_append]
  exact Nat.le_add_right _ _

theorem replaced_case (n : Nat) (h : n = 0 ∨ 5 < n) : n = 0 ∨ 4 < n := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Nat.lt_of_succ_lt h)

/-- The new `h` is another fact than the old one. -/
theorem same_label (a b : Nat) (h : a < b ∧ b < 7) : a < 7 := by
  obtain ⟨h', h⟩ := h
  exact Nat.lt_trans h' h

end EnglishExamples
