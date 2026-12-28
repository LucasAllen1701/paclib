/-! Small declarations for `scripts/graph/test.py`. What each one uses is in that file. -/

namespace GraphExamples

/-- A `structure` with `code`. -/
structure Box where
  size : Nat
  pos : 0 < size

def double (n : Nat) : Nat := n + n

theorem double_eq (n : Nat) : double n = 2 * n := by
  simp only [double]
  omega

@[simp] theorem double_zero : double 0 = 0 := by rw [double_eq]

/-- Through a constructor, and through a proof that Lean cuts out of the definition. -/
def Box.twice (b : Box) : Box := ⟨double b.size, by have := b.pos; simp only [double_eq]; omega⟩

/-- The same proof again. Lean may use the piece that it cut out before. -/
def Box.twice' (b : Box) : Box := ⟨double b.size, by have := b.pos; simp only [double_eq]; omega⟩

/-- Through a projection only. -/
theorem Box.ne_zero (b : Box) : b.size ≠ 0 := Nat.ne_of_gt b.pos

/-- `simp` finds `double_zero` without being told. -/
theorem simp_finds : double (double 0) = 0 := by simp

@[simp] theorem double_one : double 1 = 2 := rfl

/-- `simp` leaves no trace of a lemma that holds by `rfl`, so `double_one` is missing here. -/
theorem simp_leaves_no_trace : double (double 1) = 4 := by simp; rfl

private theorem hidden (n : Nat) : double n = n + n := rfl

theorem uses_hidden (n : Nat) : double n = n + n := hidden n

/-- Defined by recursion that is not on a part of `n`. -/
def halve (n : Nat) : Nat := if n < 2 then 0 else halve (n - 2) + 1
termination_by n

theorem halve_zero : halve 0 = 0 := by rw [halve]; rfl

mutual
inductive Even' : Nat → Prop
  | zero : Even' 0
  | succ {n : Nat} : Odd' n → Even' (n + 1)
inductive Odd' : Nat → Prop
  | succ {n : Nat} : Even' n → Odd' (n + 1)
end

theorem odd_one : Odd' 1 := .succ .zero

theorem alone : 1 + 1 = 2 := rfl

end GraphExamples
