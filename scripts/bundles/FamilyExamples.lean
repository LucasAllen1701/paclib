import Paclib.Tactic.Families
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Basic.Real.Basic

/-!
What `#family` has to say about bundles from docs/bundles.md and some small ones (docs/families.md). Lean fails on this file when an answer changes:

  lake build paclib && lake env lean scripts/bundles/FamilyExamples.lean

"All pairs" and the like are explained in `Paclib/Tactic/Families.lean`.
-/

universe u

section Rings

variable {R₁ R₂ R₃ R₄ : Type u} [Semiring R₁] [Semiring R₂] [Semiring R₃] [Semiring R₄]
  {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} {σ₂₃ : R₂ →+* R₃} {σ₃₂ : R₃ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₃₁ : R₃ →+* R₁}
  {σ₃₄ : R₃ →+* R₄} {σ₄₃ : R₄ →+* R₃} {σ₂₄ : R₂ →+* R₄} {σ₁₄ : R₁ →+* R₄}

/-! Row 3 of the table for Mathlib: a map for every pair. That the pairs are inverse follows from the triples. -/

theorem row3 (_ : RingHomInvPair σ₁₂ σ₂₁) (_ : RingHomInvPair σ₂₁ σ₁₂) (_ : RingHomInvPair σ₂₃ σ₃₂) (_ : RingHomInvPair σ₃₂ σ₂₃)
    (_ : RingHomInvPair σ₁₃ σ₃₁) (_ : RingHomInvPair σ₃₁ σ₁₃) (_ : RingHomCompTriple σ₁₂ σ₂₃ σ₁₃) (_ : RingHomCompTriple σ₃₂ σ₂₁ σ₃₁) :
    True := trivial

/--
info: R₁, R₂, R₃ ↦ any number, all pairs
{I : Type} (R : I → Type u) [(i : I) → Semiring (R i)] (σ : (i j : I) → R i →+* R j)
  ∀ (i : I), σ i i = RingHom.id (R i)
  ∀ (i j k : I), RingHomCompTriple (σ i j) (σ j k) (σ i k)
follows:
  ∀ (i j : I), RingHomInvPair (σ i j) (σ j i)
-/
#guard_msgs (whitespace := lax) in
#family row3

/-! Rows 8 and 17: the same family for both, of four rings and of three. -/

theorem row8 (_ : RingHomInvPair σ₁₂ σ₂₁) (_ : RingHomInvPair σ₂₁ σ₁₂) (_ : RingHomCompTriple σ₁₂ σ₂₃ σ₁₃) (_ : RingHomInvPair σ₃₄ σ₄₃)
    (_ : RingHomInvPair σ₄₃ σ₃₄) (_ : RingHomCompTriple σ₂₁ σ₁₄ σ₂₄) (_ : RingHomCompTriple σ₂₄ σ₄₃ σ₂₃) (_ : RingHomCompTriple σ₁₃ σ₃₄ σ₁₄) :
    True := trivial

/--
info: R₁, R₂, R₃, R₄ ↦ any number, a preorder
{I : Type} [Preorder I] (R : I → Type u) [(i : I) → Semiring (R i)] (σ : (i j : I) → i ≤ j → R i →+* R j)
  ∀ (i : I), σ i i ⋯ = RingHom.id (R i)
  ∀ (i j k : I) (h1 : i ≤ j) (h2 : j ≤ k), RingHomCompTriple (σ i j h1) (σ j k h2) (σ i k ⋯)
follows:
  ∀ (i j : I) (h1 : i ≤ j) (h2 : j ≤ i), RingHomInvPair (σ i j h1) (σ j i h2)
-/
#guard_msgs (whitespace := lax) in
#family row8

theorem row17 (_ : RingHomInvPair σ₁₂ σ₂₁) (_ : RingHomInvPair σ₂₁ σ₁₂) (_ : RingHomCompTriple σ₃₂ σ₂₁ σ₃₁) (_ : RingHomCompTriple σ₃₁ σ₁₂ σ₃₂) :
    True := trivial

/--
info: R₁, R₂, R₃ ↦ any number, a preorder
{I : Type} [Preorder I] (R : I → Type u) [(i : I) → Semiring (R i)] (σ : (i j : I) → i ≤ j → R i →+* R j)
  ∀ (i : I), σ i i ⋯ = RingHom.id (R i)
  ∀ (i j k : I) (h1 : i ≤ j) (h2 : j ≤ k), RingHomCompTriple (σ i j h1) (σ j k h2) (σ i k ⋯)
follows:
  ∀ (i j : I) (h1 : i ≤ j) (h2 : j ≤ i), RingHomInvPair (σ i j h1) (σ j i h2)
-/
#guard_msgs (whitespace := lax) in
#family row17

/-! One map between two rings: nothing is said twice, so there is no family. -/

theorem oneMap (_ : Function.Injective σ₁₂) (_ : Function.Surjective σ₁₂) : True := trivial

/--
info: no family
-/
#guard_msgs (whitespace := lax) in
#family oneMap

end Rings

/-! Row 9: `≠` for every pair is injectivity. -/

theorem row9 (i₁ i₂ i₃ : Fin 3) (_ : i₁ ≠ i₂) (_ : i₁ ≠ i₃) (_ : i₂ ≠ i₃) : True := trivial

/--
info: i₁, i₂, i₃ ↦ any number, all pairs
{I : Type} (x : I → Fin 3)
  Function.Injective x
-/
#guard_msgs (whitespace := lax) in
#family row9

/-! Row 11: a strictly monotone sequence in a set. -/

theorem row11 (S : Set ℝ) (x y : ℝ) (_ : x ∈ S) (_ : y ∈ S) (_ : x < y) : True := trivial

/--
info: x, y ↦ any number, a preorder
{I : Type} [Preorder I] (S : Set ℝ) (x : I → ℝ)
  ∀ (i : I), x i ∈ S
  StrictMono x
-/
#guard_msgs (whitespace := lax) in
#family row11

theorem chain {J : Type u} [PartialOrder J] (i j k : J) (_ : i ≤ j) (_ : j ≤ k) : True := trivial

/--
info: i, j, k ↦ any number, a preorder
{I : Type} [Preorder I] (J : Type u) [PartialOrder J] (x : I → J)
  Monotone x
-/
#guard_msgs (whitespace := lax) in
#family chain

/-! Only `b` and `c` play the same role here. -/

theorem fork {α : Type u} (a b c : α) (_ : a ≠ b) (_ : a ≠ c) : True := trivial

/--
info: b, c ↦ any number, all pairs
{I : Type} (α : Type u) (a : α) (b : I → α)
  ∀ (i : I), a ≠ b i
-/
#guard_msgs (whitespace := lax) in
#family fork

/-! Four points in a circle, each different from the next. No rule says which pairs are different, so the family has a relation. -/

theorem circle {α : Type u} (a b c d : α) (_ : a ≠ b) (_ : b ≠ c) (_ : c ≠ d) (_ : d ≠ a) : True := trivial

/--
info: a, b, c, d ↦ any number, a relation
{I : Type} (r : I → I → Prop) (α : Type u) (a : I → α)
  ∀ (i j : I), r i j → a i ≠ a j
-/
#guard_msgs (whitespace := lax) in
#family circle
