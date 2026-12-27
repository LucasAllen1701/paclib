/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import CaseStudies.CSLib.Original
import Paclib.Logic.Relation.Square

/-!
# Confluence, commutation and simulation are squares

Links from twelve definitions of CSLib and one of Mathlib to `Paclib.Relation.Square`, and then some of CSLib's theorems from the
lemmas that paclib proves once. CSLib proves them one after the other in `Relation/Confluence.lean` and `Semantics/LTS/Simulation.lean`.

To check the links against CSLib itself, replace the first import by `Cslib.Foundations.Semantics.LTS.Bisimulation` and
`Cslib.Foundations.Relation.Confluence`.
-/

namespace Paclib.CSLib

open _root_.Relation Cslib

variable {α β : Type*} {r r₁ r₂ : α → α → Prop}

/-! ## The definitions -/

theorem diamondCommute_iff : DiamondCommute r₁ r₂ ↔ Relation.Square r₁ r₂ r₂ r₁ := Iff.rfl

theorem diamond_iff : Diamond r ↔ Relation.Square r r r r := Iff.rfl

theorem commute_iff :
    Commute r₁ r₂ ↔ Relation.Square (ReflTransGen r₁) (ReflTransGen r₂) (ReflTransGen r₂) (ReflTransGen r₁) := Iff.rfl

theorem confluent_iff :
    Confluent r ↔ Relation.Square (ReflTransGen r) (ReflTransGen r) (ReflTransGen r) (ReflTransGen r) := Iff.rfl

theorem semiCommute_iff :
    SemiCommute r₁ r₂ ↔ Relation.Square r₁ (ReflTransGen r₂) (ReflTransGen r₂) (ReflTransGen r₁) := Iff.rfl

theorem semiConfluent_iff :
    SemiConfluent r ↔ Relation.Square r (ReflTransGen r) (ReflTransGen r) (ReflTransGen r) := Iff.rfl

theorem locallyCommute_iff : LocallyCommute r₁ r₂ ↔ Relation.Square r₁ r₂ (ReflTransGen r₂) (ReflTransGen r₁) := Iff.rfl

theorem locallyConfluent_iff : LocallyConfluent r ↔ Relation.Square r r (ReflTransGen r) (ReflTransGen r) := Iff.rfl

theorem stronglyCommute_iff : StronglyCommute r₁ r₂ ↔ Relation.Square r₁ r₂ (ReflGen r₂) (ReflTransGen r₁) := Iff.rfl

theorem stronglyConfluent_iff : StronglyConfluent r ↔ Relation.Square r r (ReflGen r) (ReflTransGen r) := Iff.rfl

section Simulation

variable {State₁ State₂ State₃ Label : Type*} {lts₁ : LTS State₁ Label} {lts₂ : LTS State₂ Label} {lts₃ : LTS State₃ Label}
  {R : State₁ → State₂ → Prop} {S : State₂ → State₃ → Prop}

theorem isSimulation_iff :
    lts₁.IsSimulation lts₂ R ↔ ∀ μ, Relation.Square R (lts₁.Tr · μ ·) (lts₂.Tr · μ ·) R :=
  ⟨fun h μ _ _ _ hR => h hR μ _, fun h _ _ hR μ _ => h μ hR⟩

/-- A bisimulation is a square in each direction. -/
theorem isBisimulation_iff : lts₁.IsBisimulation lts₂ R ↔
    ∀ μ, Relation.Square R (lts₁.Tr · μ ·) (lts₂.Tr · μ ·) R ∧
      Relation.Square (Function.swap R) (lts₂.Tr · μ ·) (lts₁.Tr · μ ·) (Function.swap R) :=
  ⟨fun h μ => ⟨fun _ _ _ hR => (h hR μ).1 _, fun _ _ _ hR => (h hR μ).2 _⟩,
    fun h _ _ hR μ => ⟨fun _ => (h μ).1 hR, fun _ => (h μ).2 hR⟩⟩

/-- Mathlib's fibrations are squares along the graph of a function. -/
theorem fibration_iff {rα : α → α → Prop} {rβ : β → β → Prop} {f : α → β} :
    Fibration rα rβ f ↔
      Relation.Square (fun b a => f a = b) (Function.swap rβ) (Function.swap rα) (fun b a => f a = b) := by
  constructor
  · rintro h _ a b rfl hb
    exact h hb
  · exact fun h a b hb => h rfl hb

/-! ## Theorems of CSLib and Mathlib, from the shared lemmas -/

/-- `IsSimulation.comp` -/
example (h : lts₁.IsSimulation lts₂ R) (h' : lts₂.IsSimulation lts₃ S) : lts₁.IsSimulation lts₃ (Comp R S) :=
  isSimulation_iff.2 fun μ => (isSimulation_iff.1 h μ).comp_left (isSimulation_iff.1 h' μ)

/-- `IsSimulation.sup`: a simulation is a square whose first and last sides both grow -/
example {R' : State₁ → State₂ → Prop} (h : lts₁.IsSimulation lts₂ R) (h' : lts₁.IsSimulation lts₂ R') :
    lts₁.IsSimulation lts₂ (R ⊔ R') :=
  isSimulation_iff.2 fun μ => ((isSimulation_iff.1 h μ).mono le_rfl le_rfl le_rfl le_sup_left).sup_left
    ((isSimulation_iff.1 h' μ).mono le_rfl le_rfl le_rfl le_sup_right)

/-- `IsSimulation.mono` -/
example {lts₁' : LTS State₁ Label} {lts₂' : LTS State₂ Label} (h₁ : lts₁'.Tr ≤ lts₁.Tr) (h₂ : lts₂.Tr ≤ lts₂'.Tr)
    (h : lts₁.IsSimulation lts₂ R) : lts₁'.IsSimulation lts₂' R :=
  isSimulation_iff.2 fun μ => (isSimulation_iff.1 h μ).mono le_rfl (h₁ · μ) (h₂ · μ) le_rfl

end Simulation

/-- `DiamondCommute.to_commute` -/
example (h : DiamondCommute r₁ r₂) : Commute r₁ r₂ := commute_iff.2 (diamondCommute_iff (r₁ := r₁) (r₂ := r₂).1 h).reflTransGen

/-- `Diamond.to_confluent` -/
example (h : Diamond r) : Confluent r := confluent_iff.2 (diamond_iff (r := r).1 h).reflTransGen

/-- `SemiCommute.to_commute` -/
example (h : SemiCommute r₁ r₂) : Commute r₁ r₂ := commute_iff.2 (semiCommute_iff (r₁ := r₁) (r₂ := r₂).1 h).reflTransGen_of_reflTransGen

/-- `StronglyCommute.to_commute` -/
example (h : StronglyCommute r₁ r₂) : Commute r₁ r₂ := commute_iff.2 (stronglyCommute_iff.1 h).reflTransGen_of_reflGen

/-- `LocallyCommute.commute_of_terminating_sup` -/
example (h : LocallyCommute r₁ r₂) (ht : Terminating (r₁ ⊔ r₂)) : Commute r₁ r₂ :=
  commute_iff.2 <| (locallyCommute_iff (r₁ := r₁) (r₂ := r₂).1 h).of_wellFounded ht

/-- Newman's lemma, `LocallyConfluent.terminating_toConfluent` -/
example (h : LocallyConfluent r) (ht : Terminating r) : Confluent r :=
  confluent_iff.2 <| (locallyConfluent_iff (r := r).1 h).of_wellFounded (by rwa [sup_idem])

/-- `DiamondCommute.join_left` -/
example {r₃ : α → α → Prop} (h : DiamondCommute r₁ r₃) (h' : DiamondCommute r₂ r₃) : DiamondCommute (r₁ ⊔ r₂) r₃ :=
  diamondCommute_iff.2 (((diamondCommute_iff (r₁ := r₁) (r₂ := r₃).1 h).mono le_rfl le_rfl le_rfl le_sup_left).sup_left
    ((diamondCommute_iff (r₁ := r₂) (r₂ := r₃).1 h').mono le_rfl le_rfl le_rfl le_sup_right))

/-- Mathlib's `Relation.church_rosser` -/
example {a b c : α} (h : ∀ a b c, r a b → r a c → ∃ d, ReflGen r b d ∧ ReflTransGen r c d) (hab : ReflTransGen r a b)
    (hac : ReflTransGen r a c) : Join (ReflTransGen r) b c :=
  Relation.Square.reflTransGen_of_reflGen (fun _ _ _ => h _ _ _) hab hac

/-- Mathlib's `Acc.of_fibration` -/
example {rα : α → α → Prop} {rβ : β → β → Prop} {f : α → β} (h : Fibration rα rβ f) {a : α} (ha : Acc rα a) : Acc rβ (f a) :=
  (fibration_iff.1 h).acc_swap rfl ha

end Paclib.CSLib
