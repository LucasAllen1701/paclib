import Mathlib
import Paclib.Tactic.Gen

/-!
# Examples for the generalizer (docs/generalize.md)

Run by CI with `lake env lean scripts/gen/Examples.lean`. Each `example` states what the general
declaration should say.
-/

namespace Paclib.GenExamples

/-! ## Lemmas: a constant, and the property of it that the proof uses -/

theorem le_of_mem {α : Type*} [Preorder α] {a b x : α} (h : x ∈ Set.Icc a b) : a ≤ b := by
  rw [Set.mem_Icc] at h; exact h.1.trans h.2

generalize_decl le_of_mem_gen := le_of_mem over Set.Icc

example {α : Type*} [Preorder α] (I : α → α → Set α) (hI : ∀ {a b x : α}, x ∈ I a b ↔ a ≤ x ∧ x ≤ b)
    {a b x : α} (h : x ∈ I a b) : a ≤ b :=
  le_of_mem_gen I hI h

/-! ## Lemmas: an operation -/

theorem add_reverse (a b c : ℕ) : a + b + c = c + b + a := by
  rw [Nat.add_comm a b, Nat.add_comm, ← Nat.add_assoc]

generalize_decl add_reverse_gen := add_reverse over (· + · : ℕ → ℕ → ℕ)

example (op : ℕ → ℕ → ℕ) (comm : ∀ a b, op a b = op b a) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b c : ℕ) : op (op a b) c = op (op c b) a :=
  add_reverse_gen op comm assoc a b c

/-! ## Lemmas: a type, and the weakest classes that the proof can do with -/

theorem sq_add_one_nonneg (x : ℝ) : 0 ≤ x ^ 2 + 1 := by positivity

generalize_decl sq_add_one_nonneg_gen := sq_add_one_nonneg over ℝ

example {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (x : R) : 0 ≤ x ^ 2 + 1 :=
  sq_add_one_nonneg_gen R x

theorem add_mul_comm {a b c : ℝ} : a * c + b * c = c * (a + b) := by ring

generalize_decl add_mul_comm_gen := add_mul_comm over ℝ

example {R : Type*} [CommSemiring R] {a b c : R} : a * c + b * c = c * (a + b) := add_mul_comm_gen R

/-! ## Definitions: the old one is a value of the new one -/

def double (n : ℕ) : ℕ := n + n

generalize_decl (keep) diagonal := double over (op := (· + · : ℕ → ℕ → ℕ))

example (op : ℕ → ℕ → ℕ) (n : ℕ) : diagonal op n = op n n := rfl
example (n : ℕ) : double n = diagonal (· + ·) n := diagonal.eq_old n

/-! ## Several definitions: the one that covers them, with a link to each -/

-- SPEC §9.2's lead example
generalize_decl Preserves := Monotone, StrictMono, Antitone

example {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) (f : α → β) :
    Preserves α r β s f = ∀ ⦃a b : α⦄, r a b → s (f a) (f b) := rfl

example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) : Monotone f ↔ Preserves α (· ≤ ·) β (· ≤ ·) f :=
  Preserves.monotone_iff f

example {α β : Type*} [Preorder α] [Preorder β] (f : α → β) : Antitone f ↔ Preserves α (· ≤ ·) β (· ≥ ·) f :=
  Preserves.antitone_iff f

generalize_decl Preserves.comp := Monotone.comp over LE.le

example {α β γ : Type*} (r : α → α → Prop) (s : β → β → Prop) (t : γ → γ → Prop) {g : β → γ} {f : α → β}
    (hg : Preserves β s γ t g) (hf : Preserves α r β s f) : Preserves α r γ t (g ∘ f) :=
  Preserves.comp r s t hg hf

-- two structures
generalize_decl PullsBack := Continuous, Measurable

example {X Y : Type*} (o : Set Y → Prop) (o' : Set X → Prop) (f : X → Y) :
    PullsBack Y o X o' f = ∀ s, o s → o' (f ⁻¹' s) := rfl

-- a type written with an abbreviation, and rules with parameters of their own (as in the refutations of
-- `Paclib.IsDerivationOf`)
abbrev Words (α : Type) := List (List α)
def Extends {α : Type} (_ : Words α) (u v : List α) : Prop := u <+: v
def Exceeds (k m n : ℕ) : Prop := m + k ≤ n
def WordChain {α : Type} (Φ l : Words α) : Prop := l.Pairwise (Extends Φ) ∧ [] ∈ l
def NumberChain (k : ℕ) (l : List ℕ) : Prop := l.Pairwise (Exceeds k) ∧ k ∈ l

generalize_decl (keep) ChainOf := WordChain, NumberChain

example {A : Type} (R : A → A → Prop) (l : List A) (a : A) : ChainOf A R l a = (l.Pairwise R ∧ a ∈ l) := rfl

/-! ## The rules of SPEC §9.4 -/

/-- error: not kept: no useful lemma was found that holds for all of them. -/
#guard_msgs (error, substring := true) in
generalize_decl Nothing := Function.Injective, Function.Surjective

/-- error: not kept: it covers one definition; -/
#guard_msgs (error, substring := true) in
generalize_decl diagonal' := double over (op := (· + · : ℕ → ℕ → ℕ))

/-- error: not kept: a new hypothesis is nearly the theorem. -/
#guard_msgs (error, substring := true) in
generalize_decl isLUB_image_gen := OrderIso.isLUB_image' over IsLUB

end Paclib.GenExamples
