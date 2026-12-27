/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

`IsNetwork`, `density` and `networkWeight` are copied from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f),
`FormalConjecturesForMathlib/Topology/CardinalInvariants.lean`, Apache 2.0: Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.Module.SpanRank
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.Topology.Bases
import Paclib.SetTheory.Cardinal.LeastCard

/-!
# Cofinality, rank, density and network weight are least cardinalities

Links from two definitions of Mathlib and two of formal-conjectures to `Paclib.leastCard`, and then some of their theorems from the
lemmas that paclib proves once.
-/

universe u v

open Cardinal

namespace TopologicalSpace

variable (X : Type*) [TopologicalSpace X]

variable {X} in
def IsNetwork (N : Set (Set X)) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → ∀ x ∈ U, ∃ n ∈ N, x ∈ n ∧ n ⊆ U

noncomputable def density : Cardinal :=
  (⨅ s : {s : Set X // Dense s}, #s.1) + ℵ₀

noncomputable def networkWeight : Cardinal :=
  (⨅ N : {N : Set (Set X) // IsNetwork N}, #N.1) + ℵ₀

end TopologicalSpace

namespace Paclib.LeastCard

open TopologicalSpace

/-! ## The definitions -/

theorem cof_eq (α : Type*) [Preorder α] : Order.cof α = leastCard (IsCofinal : Set α → Prop) := rfl

theorem spanRank_eq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) :
    p.spanRank = leastCard fun s : Set M => Submodule.span R s = p := rfl

theorem density_eq (X : Type*) [TopologicalSpace X] : density X = leastCard (Dense : Set X → Prop) + ℵ₀ := rfl

theorem networkWeight_eq (X : Type*) [TopologicalSpace X] :
    networkWeight X = leastCard (IsNetwork : Set (Set X) → Prop) + ℵ₀ := rfl

/-! ## Theorems of Mathlib and formal-conjectures, from the shared lemmas -/

/-- `Order.cof_le` -/
example {α : Type*} [Preorder α] {s : Set α} (h : IsCofinal s) : Order.cof α ≤ #s := cof_eq α ▸ leastCard_le_mk h

/-- `Submodule.FG.spanRank_le_iff_exists_span_set_card_le` -/
example {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (p : Submodule R M) {a : Cardinal} :
    p.spanRank ≤ a ↔ ∃ s : Set M, #s ≤ a ∧ Submodule.span R s = p := by
  rw [spanRank_eq, leastCard_le_iff ⟨_, p.span_eq⟩]
  simp only [and_comm]

/-- `TopologicalSpace.exists_dense_mk_add_aleph0_eq_density` -/
example (X : Type*) [TopologicalSpace X] : ∃ s : Set X, Dense s ∧ #s + ℵ₀ = density X :=
  (exists_mk_eq_leastCard ⟨_, dense_univ⟩).imp fun _ hs => ⟨hs.1, congrArg (· + ℵ₀) hs.2⟩

/-! ## The same lemma for a span and for a dense set: an image has no larger rank, and no larger density -/

example {R : Type*} {M : Type u} {N : Type v} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (p : Submodule R M) : lift.{u} (p.map f).spanRank ≤ lift.{v} p.spanRank :=
  lift_leastCard_le_of_image ⟨_, p.span_eq⟩ f fun s hs => by rw [Submodule.span_image, hs]

example {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (hf' : DenseRange f) :
    lift.{u} (leastCard (Dense : Set Y → Prop)) ≤ lift.{v} (leastCard (Dense : Set X → Prop)) :=
  lift_leastCard_le_of_image ⟨_, dense_univ⟩ f fun _ hs => hf'.dense_image hf hs

end Paclib.LeastCard
