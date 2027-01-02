/-! Small declarations for `scripts/english/test.py`. What each one says in English is in that file. Core Lean only. -/

/-- Sets as in Mathlib. -/
def Set (α : Type) : Type := α → Prop
def setOf {α : Type} (p : α → Prop) : Set α := p
instance {α : Type} : Membership α (Set α) := ⟨fun s x => s x⟩
instance {α : Type} : HasSubset (Set α) := ⟨fun s t => ∀ x, x ∈ s → x ∈ t⟩

universe u

/-- Suprema as in Mathlib. -/
class SupSet (α : Type) where
  sSup : Set α → α
def iSup {α : Type} {ι : Sort u} [SupSet α] (f : ι → α) : α := SupSet.sSup (setOf fun a => ∃ i, f i = a)
class LinearOrder (α : Type) extends LE α

set_option linter.unusedVariables false
/-- Functions with a letter as in Mathlib: a quotient map, a multiplication, and a polynomial at a linear map. -/
def Submodule.mkQ {M Q : Type} (N : M → Q) (x : M) : Q := N x
def LinearMap.lsmul (R M : Type) (a x : Nat) : Nat := a * x
abbrev Module.End (R M : Type) : Type := M → M
def Polynomial.aeval {R A : Type} (x : A) (p : List R) : A := x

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

/-- The two directions are steps, and each is said where it belongs. The first one has a new variable. -/
theorem directions (P : Nat → Prop) : (∀ n, 5 < n → P n) ↔ ∀ n, P (n + 6) := by
  have h_mp (h : ∀ n, 5 < n → P n) (n : Nat) : P (n + 6) := h (n + 6) (by omega)
  have h_mpr (h : ∀ n, P (n + 6)) (n : Nat) (hn : 5 < n) : P n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    exact h k
  show (∀ n, 5 < n → P n) ↔ ∀ n, P (n + 6)
  exact ⟨h_mp, h_mpr⟩

/-- A step that only one case uses is said there. -/
theorem in_a_case (a b : Nat) (h : a < b ∨ b < a) : a ≠ b := by
  have h_of_lt (h : a < b) : a ≠ b := Nat.ne_of_lt h
  have h_of_gt (h : b < a) : a ≠ b := fun hab => Nat.lt_irrefl a (hab ▸ h)
  show a ≠ b
  rcases h with h | h
  · exact h_of_lt h
  · exact h_of_gt h

/-- The notes of a calculation are at its right. -/
theorem notes (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) : a * c + 1 ≤ b * d + 1 :=
  calc a * c + 1 ≤ b * c + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right c hab)
    _ ≤ b * d + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left b hcd)

/-- A long fact gets a number, and its bound variables can have other names later. -/
theorem numbers (f g : Nat → Nat) (h : ∀ firstNumber secondNumber : Nat, firstNumber < secondNumber → f firstNumber + g firstNumber < f secondNumber + g secondNumber)
    (a : Nat) : f a + g a < f (a + 2) + g (a + 2) := by
  have h_first : f a + g a < f (a + 1) + g (a + 1) := h a (a + 1) (Nat.lt_succ_self a)
  have h_second : f (a + 1) + g (a + 1) < f (a + 2) + g (a + 2) := h (a + 1) (a + 2) (Nat.lt_succ_self (a + 1))
  show f a + g a < f (a + 2) + g (a + 2)
  exact Nat.lt_trans h_first h_second

/-- Inside the binder `n` there is another `n`. -/
theorem shadowed (P : Nat → Nat → Prop) (h : ∀ n, n = 0 → ∀ m, P n m) : ∀ n, n = 0 → ∀ m, P n m := by
  have h_all : ∀ k, k = 0 → ∀ n, P k n := fun n hn m => h n hn m
  show ∀ n, n = 0 → ∀ m, P n m
  exact h_all

/-- `cases` gives the new variable the name of the old one. -/
theorem same_name_again (n : Nat) (h : 0 < n) : ∃ m, n = m + 1 := by
  rcases n with _ | n
  · exact absurd h (Nat.lt_irrefl 0)
  · exact ⟨n, rfl⟩

/-- The same reason for each case. -/
theorem each_case (n : Nat) (h : n = 1 ∨ n = 2) : 0 < n := by
  rcases h with rfl | rfl <;> decide

/-- A formula with words in it has the Lean name in their place, and the text says once what that is. A sequence of rewrites is a calculation. -/
theorem rewrites (l l' : List Nat) : (l ++ l').reverse.length = l'.length + l.length := by
  rw [List.length_reverse, List.length_append, Nat.add_comm]

/-- What changes the right side comes at the end, and `rwa` ends with a hypothesis. -/
theorem rewrites_right (l : List Nat) (n : Nat) (h : l.length = n + n) : l.reverse.length = 2 * n := by
  rw [List.length_reverse, Nat.two_mul]
  exact h

/-- The induction hypothesis is a reason by its name, and the last case ends with "as required". -/
theorem induction_chain (ls : List (List Nat)) : ls.flatten.length = (ls.map List.length).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons, List.length_append, ih, List.map_cons, List.sum_cons]

/-- `List.reverse_eq_iff` changes the claim and not one of its sides, so this is not a calculation. -/
theorem rewrites_claim (l l' : List Nat) (h : l = l'.reverse) : l.reverse = l' := by
  rw [List.reverse_eq_iff, h]

/-- What `Subsingleton.elim` needs to know about `α` is a hypothesis. -/
theorem condition [Subsingleton α] (f : β → α) (x y : β) : f x = f y := Subsingleton.elim (f x) (f y)

/-- `h_side` has nothing to do with the steps around it, so it is said where it is used, and `h_mul` follows from the step before it. -/
theorem order_of_steps (f : Nat → Nat) (n : Nat) (hf : ∀ x, f x = x * x + 2 * x + 1 + n * n * n) (hn : n = 0) : (∃ y, ∀ x, x = y → f x = 1) ∧ 0 < n + 1 := by
  have h_zero : f 0 = 0 * 0 + 2 * 0 + 1 + n * n * n := hf 0
  have h_side : 0 < n + 1 := Nat.succ_pos n
  have h_all (x : Nat) (hx : x = 0) : f x = 1 := by
    simp [hx, h_zero, hn]
  show (∃ y, ∀ x, x = y → f x = 1) ∧ 0 < n + 1
  exact And.intro (Exists.intro 0 h_all) h_side

/-- Several variables are in one "there exist", and a condition is not in brackets. -/
theorem exist_two (s : Set Nat) (f : Nat → Nat) (h : (∀ n, f n ∈ s) → ∃ i, i ∈ s ∧ ∃ j, j ∉ s ∧ f i = j) (hf : ∀ n, f n ∈ s) : ∃ i, i ∈ s ∧ ∃ j, j ∉ s ∧ f i = j := h hf

/-- The claim in the middle says where it ends. In the base case `m` is `n`, in the other case `k + 1`, and the case is not the end of the proof. -/
theorem base_case (f : Nat → Nat) (hf : ∀ n, f n ≤ f (n + 1)) (n m : Nat) (h : n ≤ m) : f n < f m + 1 := by
  have h_le {a b : Nat} (hab : Nat.le a b) (ha : 0 < f a) : 0 < f b := by
    induction hab with
    | refl => exact ha
    | step _ ih => exact Nat.lt_of_lt_of_le ih (hf _)
  have h_mono {a b : Nat} (hab : Nat.le a b) : f a ≤ f b := by
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (hf _)
  show f n < f m + 1
  exact Nat.lt_succ_of_le (h_mono h)

/-- `h e` says that `e` contradicts `h`. -/
theorem contradicts (n : Nat) (h : ¬n < 5) : ¬n ≤ 4 := by
  intro hn
  exact h (Nat.lt_succ_of_le hn)

/-- A set that a fact is used for has a letter, and `⟨a, ha⟩` says that `a` is in it. -/
theorem letter (r : Nat → Nat → Prop) (h : ∀ s : Set Nat, (∃ i, i ∈ s) → (∃ j, j ∉ s) → ∃ i, i ∈ s ∧ ∃ j, j ∉ s ∧ r i j)
    (n a b : Nat) (ha : Nat.Coprime n a) (hb : ¬Nat.Coprime n b) : ∃ x, Nat.Coprime n x ∧ ∃ y, r x y := by
  obtain ⟨x, hx, y, _, hr⟩ := h (setOf fun k => Nat.Coprime n k) ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨x, hx, y, hr⟩

/-- `A < u` is a condition of the step, although every use of it has the same fact there: `u` and `A` are not the same. -/
theorem condition_stays (f : Nat → Nat) (n : Nat) (hn : f n < f (n + 1)) : f n + 1 ≤ f (n + 1) ∧ f n ≤ f (n + 1) := by
  have h_succ_le (A u : Nat) (hA : A < u) : A + 1 ≤ u := Nat.succ_le_of_lt hA
  show f n + 1 ≤ f (n + 1) ∧ f n ≤ f (n + 1)
  exact ⟨h_succ_le (f n) (f (n + 1)) hn, Nat.le_of_lt hn⟩

/-- The two cases of a proof of an equivalence are not its two directions. -/
theorem cases_of_iff (n m : Nat) (h : n = m) : n < 5 ↔ m < 5 := by
  by_cases hn : n < 5
  · exact iff_of_true hn (h ▸ hn)
  · exact iff_of_false hn (h ▸ hn)

/-- The join in a lattice is `⋁`, and only that of numbers is "sup". A condition on `i` is below the sign. -/
theorem joins [SupSet α] [LE α] [LinearOrder β] [SupSet β] (s : Set Nat) (p : Nat → Prop) (N : Nat → α) (f : Nat → β)
    (h : (iSup fun i => iSup fun _ : i ∈ s => N i) ≤ (iSup fun i => iSup fun _ : ¬p i => N i) ∧ iSup f ≤ f 0) :
    iSup f ≤ f 0 ∧ (iSup fun i => iSup fun _ : i ∈ s => N i) ≤ iSup fun i => iSup fun _ : ¬p i => N i := And.symm h

/-- A subset of `s` is not also one of `α`, and "we have" comes after a condition. -/
theorem subsets (f : Set α → Nat) (s : Set α) (h : ∃ t, t ⊆ s ∧ ∀ u, u ⊆ s → f u ≠ 0 → f u ≤ f t) : ∃ t, t ⊆ s ∧ ∀ u, u ⊆ s → f u ≠ 0 → f u ≤ f t := h

/-- `h_lt` is used again after the next step, so it has a number, and the last sentence says that it contradicts that. `h_le` is used only right after it. -/
theorem number_or_not (f g : Nat → Nat) (m : Nat) (hf : ∀ k, f k < g k) (hg : g m = f m) (hm : 0 < m) : m = 0 ∧ f 1 + f 1 ≤ g 1 + f 1 := by
  have h_lt (k j : Nat) (hj : j ≤ f k) (hk : 0 < k) : j + f k < g k + j := Nat.add_comm j (f k) ▸ Nat.add_lt_add_right (hf k) j
  have h_le (k j : Nat) (hj : j ≤ f k) (hk : 0 < k) : j + f k ≤ g k + j := Nat.le_of_lt (h_lt k j hj hk)
  have h_one (k : Nat) (hk : 0 < k) : f k + f k ≤ g k + f k := h_le k (f k) (Nat.le_refl _) hk
  exfalso
  exact Nat.not_le_of_gt (h_lt m 0 (Nat.zero_le _) hm) (Nat.le_trans (Nat.le_of_eq hg) (Nat.le_add_left _ 0))

/-- The quotient map is `π`, or `σ` where `π` is a variable, and the one for `L` has its own letter. -/
theorem quotient_maps (N L : α → Nat) (x : α) (π : Nat) (h : 2 * Submodule.mkQ N x < Submodule.mkQ L x ∧ π = 0) :
    π = 0 ∧ 2 * Submodule.mkQ N x < Submodule.mkQ L x := And.symm h

/-- Multiplication by `a` is `T_{a}`. The proof says so before the first sentence with it, and the variable `x` of its formula is `y` if there is an `x`. -/
theorem multiplication (x a b : Nat) (h : ∀ n, n * b = b) : ∃ n, LinearMap.lsmul Nat Nat n b = b := by
  have h_mul : LinearMap.lsmul Nat Nat a b = b := h a
  have h_both : LinearMap.lsmul Nat Nat a b = b ∧ LinearMap.lsmul Nat Nat x b = b := ⟨h_mul, h x⟩
  exact ⟨a, h_both.1⟩

/-- What `p(f)` is for a map `f`. For a number it needs no words. -/
theorem polynomial_at (p : List Nat) (f : Module.End Nat α) (n : Nat) (h : Polynomial.aeval f p = f ∧ Polynomial.aeval n p = n) :
    Polynomial.aeval n p = n ∧ Polynomial.aeval f p = f := And.symm h

end EnglishExamples
