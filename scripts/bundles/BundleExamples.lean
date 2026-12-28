/-!
Small theorems for `scripts/bundles/test.py`, which says what the search has to find in them.
-/

namespace BundleExamples

/-- a bundle that has a name: exactly this -/
structure Divides (d n : Nat) : Prop where
  pos : 0 < d
  dvd : d ∣ n

/-- a name for more than the bundle -/
def Proper (d n : Nat) : Prop := 0 < d ∧ d ∣ n ∧ d ≠ n

/-- with data that the hypotheses do not mention -/
structure Tagged where
  d : Nat
  n : Nat
  tag : Nat
  pos : 0 < d
  dvd : d ∣ n

-- `0 < d` and `d ∣ n`, three times: other names and order, `>`, and one hypothesis `∧`
theorem one (d n : Nat) (hd : 0 < d) (h : d ∣ n) : n / d * d = n := Nat.div_mul_cancel h
theorem two (m k : Nat) (h : k ∣ m) (hk : k > 0) : m / k * k = m := Nat.div_mul_cancel h
theorem three (d n : Nat) (h : 0 < d ∧ d ∣ n) : n / d * d = n := Nat.div_mul_cancel h.2
-- and in a step: `h2` uses `h1`, so it needs the hypothesis `0 < d` of `h1`, and has `d ∣ n` before its colon
theorem four (d : Nat) (hd : 0 < d) : True := by
  have h1 : d ≠ 0 := Nat.ne_of_gt hd
  have h2 (n : Nat) (h : d ∣ n) (hn : n = 0 → d = 0) : n ≠ 0 := fun e => h1 (hn e)
  trivial

-- the order of the sides of `≠` does not count: three different numbers
theorem five (a b c : Nat) (h : a ≠ b) (h' : b ≠ c) (h'' : a ≠ c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨h, h', h''⟩
theorem six (x y z : Nat) (h : y ≠ x) (h' : ¬z = x) (h'' : z ≠ y) : y ≠ x ∧ z ≠ x ∧ z ≠ y := ⟨h, h', h''⟩
theorem seven (x y z : Nat) (h : x ≠ y) (h' : z ≠ x) (h'' : y ≠ z) : x ≠ y ∧ z ≠ x ∧ y ≠ z := ⟨h, h', h''⟩

-- no bundle: `0 < a` and `0 < b` share no variable
theorem eight (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < a + b := Nat.add_pos_left ha b
theorem nine (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < b + a := Nat.add_pos_left hb a
theorem ten (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_pos ha hb

-- no bundle: `p x` for one `x` is not `∀ x, p x`
theorem eleven (p q : Nat → Prop) (x : Nat) (h : p x) (h' : q x) : p x ∧ q x := ⟨h, h'⟩
theorem twelve (p q : Nat → Prop) (x : Nat) (h : ∀ x, p x) (h' : q x) : p x ∧ q x := ⟨h x, h'⟩
theorem thirteen (p q : Nat → Prop) (h : ∀ x, p x) (h' : ∀ x, q x) : ∀ x, p x ∧ q x := fun x => ⟨h x, h' x⟩

end BundleExamples
