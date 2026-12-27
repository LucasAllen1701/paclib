import Paclib.Combinatorics.Expansion
import Paclib.Computability.Cost
import Paclib.Computability.Reduce
import Paclib.Logic.Derivation.Refutation
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Complexity.Computability.Terms
import Shared.Complexity.Definitions.BooleanMeasures
import Shared.Complexity.Definitions.DecisionTree
import Shared.Complexity.Machines.Space
import Shared.ProofSystems.Algebraic
import Shared.ProofSystems.CuttingPlanes
import Shared.ProofSystems.Expansion
import Shared.ProofSystems.Frege
import Shared.ProofSystems.LovaszSchrijver
import Shared.ProofSystems.ParityResolution
import Shared.ProofSystems.Resolution
import Shared.Quantum.Circuits.GateSets

/-!
# The definitions of the crypto-notes library that paclib's general definitions cover

usage: build the library first. Then, in its folder, with `PACLIB` the path of this repository:

    export LEAN_PATH=$(lake env printenv LEAN_PATH):$PWD/paclib-oleans
    for m in Logic/Derivation/Basic Logic/Derivation/Refutation Computability/Reduce Computability/Cost Combinatorics/Expansion; do
      mkdir -p paclib-oleans/Paclib/$(dirname $m); lean -o paclib-oleans/Paclib/$m.olean $PACLIB/Paclib/$m.lean; done
    lean $PACLIB/scripts/corpora/CryptoLinks.lean

This file imports the library itself (note 000017 of anthropics/crypto-notes, commit `a9d52cd`, on Lean 4.34.1), so it is
not part of paclib's build. Each theorem links one original to the general definition.
`CaseStudies/CryptoNotes/Families.lean` has copies of the originals that need no Turing machines, and is part of the build.
-/

namespace Paclib.CryptoLinks

theorem derivation_iff {Line : Type} {R : List Line → Line → Prop} {l : List Line} :
    ProofSystems.Derivation R l ↔ IsDerivation R l := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons _ hr hs ih => exact ih.cons hr hs

/-! ## Refutations and proofs -/

section Refutations

open ProofSystems

variable {V : Type}

theorem of_derivation {Line : Type} {R : List Line → Line → Prop} {l : List Line} {a : Line} :
    Derivation R l ∧ a ∈ l ↔ IsDerivationOf R l a := and_congr_left' derivation_iff

theorem resolution {Φ l : CNF V} : Resolution.Refutation Φ l ↔ IsDerivationOf (Resolution.Infers Φ) l [] := of_derivation

theorem parityResolution {Φ l : List (LinearClause V)} :
    ParityResolution.Refutation Φ l ↔ IsDerivationOf (ParityResolution.Infers Φ) l [] := of_derivation

theorem cuttingPlanes [Fintype V] [DecidableEq V] {Φ : CNF V} {l} :
    CuttingPlanes.Refutation Φ l ↔ IsDerivationOf (CuttingPlanes.Infers Φ) l CuttingPlanes.contradiction := of_derivation

theorem semanticCuttingPlanes [Fintype V] [DecidableEq V] {Φ : CNF V} {l} : CuttingPlanes.SemanticRefutation Φ l ↔
    IsDerivationOf (CuttingPlanes.SemanticInfers Φ) l CuttingPlanes.contradiction := of_derivation

theorem lovaszSchrijver [DecidableEq V] {Φ : CNF V} {l} :
    LovaszSchrijver.Refutation Φ l ↔ IsDerivationOf (LovaszSchrijver.Infers Φ) l (-1) := of_derivation

theorem lovaszSchrijverPlus [DecidableEq V] {Φ : CNF V} {l} :
    LovaszSchrijver.RefutationPlus Φ l ↔ IsDerivationOf (LovaszSchrijver.InfersPlus Φ) l (-1) := of_derivation

theorem polynomialCalculus {K : Type} [Field K] {Ax : MvPolynomial V K → Prop} {l} :
    PolynomialCalculus.Refutation Ax l ↔ IsDerivationOf (PolynomialCalculus.Infers Ax) l 1 := of_derivation

theorem fregeProof {F : Frege.System} {A : Frege.Formula V} {l} :
    F.Proof A l ↔ IsDerivationOf (F.Infers fun _ => False) l A := of_derivation

theorem fregeRefutation {F : Frege.System} {Φ : CNF V} {l} :
    F.Refutation Φ l ↔ IsDerivationOf (F.Infers fun A => ∃ C ∈ Φ, A.IsClause C) l (.const false) := of_derivation

end Refutations

/-! ## Reductions and decidable problems -/

section Reductions

open Complexity

variable {α γ : Type} [Coded α] [Coded γ] {A : Set α} {B : Set γ}

theorem karpReduces : KarpReduces A B ↔ ReducibleBy (fun f : α → γ => PolyTime f) (· ∈ A) (· ∈ B) := .rfl

theorem manyOneReduces : ManyOneReduces A B ↔ ReducibleBy (fun f : α → γ => TuringComputable f) (· ∈ A) (· ∈ B) := .rfl

theorem polyDecidable : PolyDecidable A ↔ ReducibleBy (fun f : α → Bool => PolyTime f) (· ∈ A) (· = true) := by
  classical exact reducibleBy_eq_true_iff.symm

theorem isDecidable : IsDecidable A ↔ ReducibleBy (fun f : α → Bool => TuringComputable f) (· ∈ A) (· = true) := by
  classical exact reducibleBy_eq_true_iff.symm

variable {X : Type*} {e : X → Tree} {p : X → Prop}

theorem pDec : PDec e p ↔ ReducibleBy (fun f : X → Bool => PTime e f) p (· = true) := by
  classical exact reducibleBy_eq_true_iff.symm

theorem cDec : CDec e p ↔ ReducibleBy (fun f : X → Bool => CTime e f) p (· = true) := by
  classical exact reducibleBy_eq_true_iff.symm

theorem spaceDec : SpaceDec e p ↔ ReducibleBy (fun f : X → Bool => SpaceFun e f) p (· = true) := by
  classical exact reducibleBy_eq_true_iff.symm

end Reductions

/-! ## What can be computed at a given cost -/

section Cost

open Complexity Shared.Quantum

variable {ι κ β : Type}

theorem hasDecisionTree {f : (ι → Bool) → β} {d : ℕ} :
    HasDecisionTree f d ↔ HasCostLE DecisionTree.depth (fun T f => T.eval = f) f d := .rfl

theorem mapInSize {B : GateSet} {F : (ι → Bool) → κ → Bool} {s : ℕ} :
    MapInSize B F s ↔ HasCostLE Circuit.size (fun C F => C.Over B ∧ C.eval = F) F s :=
  exists_congr fun _ => and_left_comm

theorem inWires {B : GateSet} {f : (ι → Bool) → Bool} {s : ℕ} :
    InWires B f s ↔ HasCostLE Circuit.wires (fun (C : Circuit ι Unit) f => C.Over B ∧ C.eval = fun x _ => f x) f s :=
  exists_congr fun _ => and_left_comm

theorem isProductOf [Fintype ι] [DecidableEq ι] {G : Set QGate} {U : Op (ι → Bool)} {s : ℕ} :
    IsProductOf G U s ↔ HasCostLE (fun C : QCircuit G ι => C.length) (fun C U => C.op = U) U s := .rfl

end Cost

/-! ## Expansion -/

section Expansion

open ProofSystems

variable {L R V : Type*} {N : L → Finset R} {r c : ℝ}

theorem isExpander : Bipartite.IsExpander N r c ↔
    ExpandsOn Set.univ (fun S : Finset L => (S.card : ℝ)) (fun S => (Bipartite.neighbors N S).card) r c :=
  Set.forall_mem_univ.symm

theorem isBoundaryExpander : Bipartite.IsBoundaryExpander N r c ↔
    ExpandsOn Set.univ (fun S : Finset L => (S.card : ℝ)) (fun S => (Bipartite.uniqueNeighbors N S).card) r c :=
  Set.forall_mem_univ.symm

variable {V : Type} [DecidableEq V] {Φ : CNF V}

theorem cnfExpands :
    Φ.Expands r c ↔ ExpandsOn {R | R.Sublist Φ} (fun R => (R.length : ℝ)) (fun R => (CNF.vars R).card) r c := .rfl

theorem cnfBoundaryExpands : Φ.BoundaryExpands r c ↔
    ExpandsOn {R | R.Sublist Φ} (fun R => (R.length : ℝ)) (fun R => (CNF.boundary R).card) r c := .rfl

end Expansion

end Paclib.CryptoLinks
