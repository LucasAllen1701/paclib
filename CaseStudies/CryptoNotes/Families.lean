import CaseStudies.CryptoNotes.Links
import CaseStudies.CryptoNotes.OriginalFamilies
import Paclib.Combinatorics.Expansion
import Paclib.Computability.Cost
import Paclib.Logic.Derivation.Refutation

/-!
# Families of definitions in the crypto-notes library that are cases of one

* `resolution_iff`, `parityResolution_iff`, `cuttingPlanes_iff`, `semanticCuttingPlanes_iff`: a refutation is an
  `IsDerivationOf` the contradiction. A system is then sound by `IsDerivationOf.induction_on`, if its rules are.
* `hasDecisionTree_iff`, `mapInSize_iff_hasCostLE`: decision trees and circuits, as `HasCostLE`.
* `isExpander_iff`, `isBoundaryExpander_iff`, `cnfExpands_iff`, `cnfBoundaryExpands_iff`: expansion, as `ExpandsOn`.

`scripts/corpora/CryptoLinks.lean` links 24 definitions, with those that need Turing machines or quantum gates. It
imports the library itself, so it is not part of this build.
-/

namespace Paclib.CryptoNotes

open ProofSystems

section Refutations

variable {Line V : Type}

theorem derivation_and_mem_iff {R : List Line → Line → Prop} {l : List Line} {a : Line} :
    Derivation R l ∧ a ∈ l ↔ IsDerivationOf R l a := and_congr_left' derivation_iff

theorem resolution_iff {Φ l : CNF V} : Resolution.Refutation Φ l ↔ IsDerivationOf (Resolution.Infers Φ) l [] :=
  derivation_and_mem_iff

theorem parityResolution_iff {Φ l : List (LinearClause V)} :
    ParityResolution.Refutation Φ l ↔ IsDerivationOf (ParityResolution.Infers Φ) l [] := derivation_and_mem_iff

theorem cuttingPlanes_iff [Fintype V] [DecidableEq V] {Φ : CNF V} {l : List (CuttingPlanes.Inequality V)} :
    CuttingPlanes.Refutation Φ l ↔ IsDerivationOf (CuttingPlanes.Infers Φ) l CuttingPlanes.contradiction :=
  derivation_and_mem_iff

theorem semanticCuttingPlanes_iff [Fintype V] [DecidableEq V] {Φ : CNF V} {l : List (CuttingPlanes.Inequality V)} :
    CuttingPlanes.SemanticRefutation Φ l ↔ IsDerivationOf (CuttingPlanes.SemanticInfers Φ) l CuttingPlanes.contradiction :=
  derivation_and_mem_iff

/-- Resolution over parities is sound, by `IsDerivationOf.induction_on`. -/
theorem parityResolution_sound {Φ l : List (LinearClause V)} (h : ParityResolution.Refutation Φ l) (x : V → Bool) :
    ¬∀ A ∈ Φ, A.Holds x := by
  have rule : (∀ A ∈ Φ, A.Holds x) → ∀ ps a, ParityResolution.Infers Φ ps a → (∀ p ∈ ps, LinearClause.Holds p x) →
      LinearClause.Holds a x := fun
    | hx, _, _, .clause h, _ => hx _ h
    | _, _, _, .implied h, hp => h x (hp _ (.head _)) (hp _ (.tail _ (.head _)))
  have empty : ¬LinearClause.Holds ([] : LinearClause V) x := fun ⟨_, h, _⟩ => List.not_mem_nil h
  show ¬∀ A ∈ Φ, A.Holds x
  exact fun hx => empty ((parityResolution_iff.1 h).induction_on (rule hx))

end Refutations

section Cost

open Complexity

variable {ι κ β : Type}

theorem hasDecisionTree_iff {f : (ι → Bool) → β} {d : ℕ} :
    HasDecisionTree f d ↔ HasCostLE DecisionTree.depth (fun T f => T.eval = f) f d := .rfl

theorem mapInSize_iff_hasCostLE {B : GateSet} {F : (ι → Bool) → κ → Bool} {s : ℕ} :
    MapInSize B F s ↔ HasCostLE Circuit.size (fun C F => C.Over B ∧ C.eval = F) F s :=
  exists_congr fun _ => and_left_comm

end Cost

section Expansion

variable {L R : Type*} {N : L → Finset R} {r c : ℝ}

theorem isExpander_iff : Bipartite.IsExpander N r c ↔
    ExpandsOn Set.univ (fun S : Finset L => (S.card : ℝ)) (fun S => (Bipartite.neighbors N S).card) r c :=
  Set.forall_mem_univ.symm

theorem isBoundaryExpander_iff : Bipartite.IsBoundaryExpander N r c ↔
    ExpandsOn Set.univ (fun S : Finset L => (S.card : ℝ)) (fun S => (Bipartite.uniqueNeighbors N S).card) r c :=
  Set.forall_mem_univ.symm

/-- A boundary expander is an expander, by `ExpandsOn.of_le`. -/
theorem isExpander_of_isBoundaryExpander (h : Bipartite.IsBoundaryExpander N r c) : Bipartite.IsExpander N r c := by
  classical exact isExpander_iff.2 <| (isBoundaryExpander_iff.1 h).of_le fun _ _ =>
    Nat.cast_le.2 (Finset.card_filter_le _ _)

variable {V : Type} [DecidableEq V] {Φ : CNF V}

theorem cnfExpands_iff :
    Φ.Expands r c ↔ ExpandsOn {R | R.Sublist Φ} (fun R => (R.length : ℝ)) (fun R => (CNF.vars R).card) r c := .rfl

theorem cnfBoundaryExpands_iff : Φ.BoundaryExpands r c ↔
    ExpandsOn {R | R.Sublist Φ} (fun R => (R.length : ℝ)) (fun R => (CNF.boundary R).card) r c := .rfl

/-- The same for the clauses of a CNF, by the same lemma. -/
theorem cnfExpands_of_boundaryExpands (h : Φ.BoundaryExpands r c) : Φ.Expands r c :=
  cnfExpands_iff.2 <| (cnfBoundaryExpands_iff.1 h).of_le fun _ _ => Nat.cast_le.2 (Finset.card_filter_le _ _)

end Expansion

end Paclib.CryptoNotes
