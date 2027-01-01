import Paclib.Tactic.AU.Same
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Which statements the antiunifier takes for the same

Run with `lake env lean scripts/au/SameExamples.lean`; CI does. `#same a b` fails when `paclib same` gives the theorems `a` and `b`
different keys, and `#differ a b` when it gives them the same one.
-/

open Lean Meta Elab Command

/-- The key of a theorem. A step of a proof is read without its local instances, and has to get the same key. -/
def keyOfThm (n : Name) : MetaM String := do
  let (a, b) ← forallTelescope (← getConstInfo n).type fun xs t => do
    let key : MetaM String := do Paclib.AU.canonKey (← Paclib.AU.canonical xs t).2.2.2
    return (← key, ← withLCtx (← getLCtx) {} key)
  unless a == b do throwError "{n} has another key as a step"
  return a

elab "#same " a:ident b:ident : command => liftTermElabM do
  let (a, b) := (← realizeGlobalConstNoOverloadWithInfo a, ← realizeGlobalConstNoOverloadWithInfo b)
  unless (← keyOfThm a) == (← keyOfThm b) do throwError "{a} and {b} have different keys"

elab "#differ " a:ident b:ident : command => liftTermElabM do
  let (a, b) := (← realizeGlobalConstNoOverloadWithInfo a, ← realizeGlobalConstNoOverloadWithInfo b)
  if (← keyOfThm a) == (← keyOfThm b) then throwError "{a} and {b} have the same key"

/-- `#key k a` defines `k` as the key that `a` has at this place of the file. -/
elab "#key " k:ident a:ident : command => do
  let v ← liftTermElabM do keyOfThm (← realizeGlobalConstNoOverloadWithInfo a)
  elabCommand (← `(def $k : String := $(Syntax.mkStrLit v)))

/-! ## The order of the type classes does not count -/

theorem order₁ {ι κ : Type*} [Fintype ι] [Fintype κ] : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
theorem order₂ {ι κ : Type*} [Fintype κ] [Fintype ι] : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
theorem order₃ {ι κ : Type*} (_ : Fintype κ) (_ : Fintype ι) : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ :=
  Fintype.card_sum
#same order₁ order₂
#same order₁ order₃

-- between the variables, and one that another one needs
theorem needs₁ {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (x : M) [Nontrivial M] [DecidableEq R] : (1 : R) • x = x :=
  one_smul R x
theorem needs₂ {R M : Type*} [DecidableEq R] [AddCommMonoid M] [Nontrivial M] [Semiring R] (x : M) [Module R M] : (1 : R) • x = x :=
  one_smul R x
#same needs₁ needs₂

-- the names of the universes do not change how the type classes are sorted
universe u
theorem univ₁ {X : Type*} [MeasurableSpace X] {E : Setoid X} (h : ∀ x, MeasurableSet {y | E x y}) :
    (∀ x, MeasurableSet {y | E x y}) ∧ Nonempty (Setoid X) := ⟨h, ⟨E⟩⟩
theorem univ₂ {X : Type u} {E : Setoid X} [MeasurableSpace X] (h : ∀ x, MeasurableSet {y | E x y}) :
    (∀ x, MeasurableSet {y | E x y}) ∧ Nonempty (Setoid X) := ⟨h, ⟨E⟩⟩
#same univ₁ univ₂

-- nor how Lean sorts the universes in `max u v`
universe v
theorem max₁ {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) (x : G) (h : x ∈ f.ker) : f x = 1 := h
theorem max₂ {G : Type v} {H : Type u} [Group G] [Group H] (f : G →* H) (x : G) (h : x ∈ f.ker) : f x = 1 := h
#same max₁ max₂

-- a type class that is a hypothesis is sorted with the hypotheses
theorem prop₁ {R : Type*} [Ring R] [NoZeroDivisors R] {u : R} {m : ℕ} (hu : orderOf u = 2 * m) (hm : m ≠ 0) :
    (∃ a : R, a * a = u) ∨ orderOf u ≠ m := .inr (by omega)
theorem prop₂ {R : Type*} [Ring R] {u : R} {m : ℕ} (hm : m ≠ 0) (hu : orderOf u = 2 * m) [NoZeroDivisors R] :
    (∃ a : R, a * a = u) ∨ orderOf u ≠ m := .inr (by omega)
#same prop₁ prop₂

-- the order of the variables does count
theorem vars₁ (m n : ℕ) (_ : 0 < m) : m ≤ m + n := Nat.le_add_right m n
theorem vars₂ (n m : ℕ) (_ : 0 < m) : m ≤ m + n := Nat.le_add_right m n
#differ vars₁ vars₂

-- but not where the hypotheses are between them
theorem between₁ (m n : ℕ) (_ : 0 < m) (_ : 0 < n) : 0 < m * n := by positivity
theorem between₂ : ∀ m : ℕ, 0 < m → ∀ n : ℕ, 0 < n → 0 < m * n := fun _ h _ h' ↦ Nat.mul_pos h h'
#same between₁ between₂

/-! ## The way Lean found an instance does not count -/

theorem way₁ (m n : ℕ) (h : m ≤ n) : m < n + 1 := Nat.lt_succ_of_le h
theorem way₂ (m n : ℕ) (h : @LE.le ℕ (instDistribLatticeNat.toLattice.toSemilatticeInf.toPartialOrder.toPreorder.toLE) m n) :
    @LT.lt ℕ (Nat.instLinearOrder.toPartialOrder.toPreorder.toLT) m (n + 1) := Nat.lt_succ_of_le h
#same way₁ way₂

-- several hypotheses, which are sorted by their type
theorem hyps₁ (a b c d : ℕ) (_ : a ≤ b) (_ : b ≤ c) (_ : c < d) (_ : a ≠ d) : a < d := by omega
theorem hyps₂ (a b c d : ℕ) (_ : a ≠ d) (_ : @LT.lt ℕ (Nat.instLinearOrder.toPartialOrder.toPreorder.toLT) c d)
    (_ : @LE.le ℕ (instDistribLatticeNat.toLattice.toSemilatticeInf.toPartialOrder.toPreorder.toLE) b c) (_ : a ≤ b) : a < d := by
  simp only [Nat.lt_iff_add_one_le] at *; omega
#same hyps₁ hyps₂

theorem pow₁ (a : ℕ) : a ^ 2 = a * a := sq a
theorem pow₂ (a : ℕ) : @HPow.hPow ℕ ℕ ℕ (@instHPow ℕ ℕ instPowNat) a 2 = a * a := sq a
#same pow₁ pow₂

/-! ## Which instance is meant does count -/

theorem top₁ {X : Type*} (s t : TopologicalSpace X) (h : s ≤ t) : @Continuous X X s t id := continuous_id_iff_le.2 h
theorem top₂ {X : Type*} (s t : TopologicalSpace X) (h : t ≤ s) : @Continuous X X t s id := continuous_id_iff_le.2 h
theorem top₃ {X : Type*} (s t : TopologicalSpace X) (_ : s ≤ t) : @Continuous X X s s id := @continuous_id X s
theorem top₄ {X : Type*} (s t : TopologicalSpace X) (_ : s ≤ t) : @Continuous X X t t id := @continuous_id X t
#differ top₁ top₂
#differ top₁ top₃
#differ top₃ top₄

-- two multiplications on a type: whichever Lean finds, the statements about the one and the other differ
section
set_option linter.overlappingInstances false
theorem two₁ {G : Type*} [m : Monoid G] [CommGroup G] (a : G) : @IsUnit G m a ∨ True := .inr trivial
theorem two₂ {G : Type*} [CommGroup G] [m : Monoid G] (a : G) : @IsUnit G m a ∨ True := .inr trivial
theorem two₃ {G : Type*} [Monoid G] [c : CommGroup G] (a : G) : @IsUnit G c.toDivInvMonoid.toMonoid a ∨ True := .inr trivial
theorem two₄ {G : Type*} [c : CommGroup G] [Monoid G] (a : G) : @IsUnit G c.toDivInvMonoid.toMonoid a ∨ True := .inr trivial
end
#same two₁ two₂
#same two₃ two₄
#differ two₁ two₃
#differ two₂ two₄

theorem unit₁ (a b : ℕ) (_ : a = b) : (⊥ : TopologicalSpace ℕ) ≤ ⊤ := bot_le
theorem unit₂ (a b : ℕ) (_ : a = b) : (⊥ : TopologicalSpace ℕ) ≤ ⊥ := bot_le
#differ unit₁ unit₂

theorem set₃ : @IsOpen ℕ ⊤ Set.univ := @isOpen_univ ℕ ⊤
theorem set₄ : @IsOpen ℕ ⊥ Set.univ := @isOpen_univ ℕ ⊥
#differ set₃ set₄

-- two norms on matrices, each found by itself where it is turned on
section
open scoped Matrix.Norms.Frobenius
theorem norm₁ (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ ‖A‖ := norm_nonneg A
#key key₁ norm₁
end
section
open scoped Matrix.Norms.Operator
theorem norm₂ (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ ‖A‖ := norm_nonneg A
#key key₂ norm₂
#guard key₁ != key₂
end
#differ norm₁ norm₂
