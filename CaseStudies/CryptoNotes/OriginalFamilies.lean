/-
Copied from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0:
`CNF.lean`, `Resolution.lean`, `ParityResolution.lean`, `CuttingPlanes.lean` and `Expansion.lean` of
`lean/shared/Shared/ProofSystems/`, and the first part of `Complexity/Definitions/DecisionTree.lean` and the last part of
`Algebra/Graphs/MultigraphDefs.lean` of `lean/shared/Shared/`. Nothing was changed inside a definition.
-/
import CaseStudies.CryptoNotes.Original
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Proof systems, decision trees and expanders in the crypto-notes library
-/

namespace ProofSystems
variable {V : Type}

/-- The literal `(v, b)` says that the variable `v` has the value `b`. -/
abbrev Literal (V : Type) := V × Bool

/-- A disjunction of literals. Its width is its length. -/
abbrev Clause (V : Type) := List (Literal V)

/-- A conjunction of clauses. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Some literal of the clause is true at `x`. -/
def Clause.Holds (C : Clause V) (x : V → Bool) : Prop := ∃ l ∈ C, x l.1 = l.2

/-- Every clause is true at `x`. -/
def CNF.Holds (Φ : CNF V) (x : V → Bool) : Prop := ∀ C ∈ Φ, C.Holds x

def CNF.Satisfiable (Φ : CNF V) : Prop := ∃ x, Φ.Holds x

/-- `Φ` is a `k`-CNF: no clause has more than `k` literals. -/
def CNF.WidthAtMost (Φ : CNF V) (k : Nat) : Prop := ∀ C ∈ Φ, C.length ≤ k

/-- The number of occurrences of literals, so an empty clause costs nothing. The number of clauses is `Φ.length`. -/
def CNF.size (Φ : CNF V) : Nat := (Φ.map List.length).sum

end ProofSystems

namespace ProofSystems.Resolution
variable {V : Type}

/-- A line contains a clause of `Φ`, an earlier line, or the resolvent of two earlier lines on a variable `v`. So weakening is
allowed at every step, and the order of literals and their repetition do not matter. -/
inductive Infers (Φ : CNF V) : List (Clause V) → Clause V → Prop
  | clause {A C} : A ∈ Φ → A ⊆ C → Infers Φ [] C
  | weaken {A C} : A ⊆ C → Infers Φ [A] C
  | resolve {A B C} (v : V) : A ⊆ (v, true) :: C → B ⊆ (v, false) :: C → Infers Φ [A, B] C

/-- A derivation of the empty clause. -/
def Refutation (Φ : CNF V) (lines : CNF V) : Prop := Derivation (Infers Φ) lines ∧ [] ∈ lines

end ProofSystems.Resolution

namespace ProofSystems
variable {V : Type}

/-- The sum modulo 2 of the listed variables at `x`. -/
def parity (x : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => x v ^^ parity x vs

/-- The equation `(vs, b)` says that the variables `vs` add up to `b` modulo 2. -/
abbrev LinearEquation (V : Type) := List V × Bool

/-- A disjunction of linear equations. -/
abbrev LinearClause (V : Type) := List (LinearEquation V)

def LinearClause.Holds (C : LinearClause V) (x : V → Bool) : Prop := ∃ e ∈ C, parity x e.1 = e.2

/-- A literal is an equation in one variable. -/
def Clause.toLinear (C : Clause V) : LinearClause V := C.map fun l => ([l.1], l.2)

def CNF.toLinear (Φ : CNF V) : List (LinearClause V) := Φ.map Clause.toLinear

namespace ParityResolution

/-- A line belongs to `Φ`, or is true wherever two premises are true. The premises may be equal. -/
inductive Infers (Φ : List (LinearClause V)) : List (LinearClause V) → LinearClause V → Prop
  | clause {C} : C ∈ Φ → Infers Φ [] C
  | implied {A B C : LinearClause V} : (∀ x, A.Holds x → B.Holds x → C.Holds x) → Infers Φ [A, B] C

/-- A derivation of the empty clause. For a CNF `Φ`, write `Refutation Φ.toLinear lines`. -/
def Refutation (Φ lines : List (LinearClause V)) : Prop := Derivation (Infers Φ) lines ∧ [] ∈ lines

end ParityResolution
end ProofSystems

namespace ProofSystems.CuttingPlanes
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The inequality `∑ v, coeff v * x v ≥ bound`. -/
@[ext] structure Inequality (V : Type) where
  coeff : V → ℤ
  bound : ℤ

def Inequality.Holds (I : Inequality V) (x : V → Bool) : Prop := I.bound ≤ ∑ v, I.coeff v * (x v).toInt

/-- The literals of the clause add up to at least 1, where `¬v` is read as `1 - v`. -/
def ofClause (C : Clause V) : Inequality V where
  coeff v := (if (v, true) ∈ C then 1 else 0) - if (v, false) ∈ C then 1 else 0
  bound := 1 - ∑ v, if (v, false) ∈ C then 1 else 0

/-- The clauses of `Φ`, and `v ≥ 0` and `-v ≥ -1` for every variable. -/
inductive Axiom (Φ : CNF V) : Inequality V → Prop
  | clause {C} : C ∈ Φ → Axiom Φ (ofClause C)
  | nonneg (v : V) : Axiom Φ ⟨fun u => if u = v then 1 else 0, 0⟩
  | le_one (v : V) : Axiom Φ ⟨fun u => if u = v then -1 else 0, -1⟩

/-- Add two lines, multiply a line by a positive integer, or divide a line by a positive integer that divides all its
coefficients and round the bound up: `(b + c - 1) / c` is `⌈b / c⌉`. -/
inductive Infers (Φ : CNF V) : List (Inequality V) → Inequality V → Prop
  | given {I} : Axiom Φ I → Infers Φ [] I
  | add (I J : Inequality V) : Infers Φ [I, J] ⟨fun v => I.coeff v + J.coeff v, I.bound + J.bound⟩
  | multiply (I : Inequality V) {c : ℤ} : 0 < c → Infers Φ [I] ⟨fun v => c * I.coeff v, c * I.bound⟩
  | divide (a : V → ℤ) (b : ℤ) {c : ℤ} : 0 < c → Infers Φ [⟨fun v => c * a v, b⟩] ⟨a, (b + c - 1) / c⟩

/-- In semantic cutting planes, a line holds at every 0/1 point where two premises hold. The premises may be equal. -/
inductive SemanticInfers (Φ : CNF V) : List (Inequality V) → Inequality V → Prop
  | given {I} : Axiom Φ I → SemanticInfers Φ [] I
  | implied {I J K : Inequality V} : (∀ x, I.Holds x → J.Holds x → K.Holds x) → SemanticInfers Φ [I, J] K

/-- The inequality `0 ≥ 1`. -/
def contradiction : Inequality V := ⟨fun _ => 0, 1⟩

def Refutation (Φ : CNF V) (lines : List (Inequality V)) : Prop := Derivation (Infers Φ) lines ∧ contradiction ∈ lines

def SemanticRefutation (Φ : CNF V) (lines : List (Inequality V)) : Prop :=
  Derivation (SemanticInfers Φ) lines ∧ contradiction ∈ lines

end ProofSystems.CuttingPlanes

namespace ProofSystems
variable {V : Type} [DecidableEq V]

def Clause.vars (C : Clause V) : Finset V := (C.map Prod.fst).toFinset

def CNF.vars (Φ : CNF V) : Finset V := Φ.toFinset.biUnion Clause.vars

/-- The variables that occur in exactly one of the clauses. -/
def CNF.boundary (Φ : CNF V) : Finset V := Φ.vars.filter fun v => Φ.countP (fun C => v ∈ C.vars) = 1

/-- Any `s ≤ r` clauses contain at least `c s` variables. -/
def CNF.Expands (Φ : CNF V) (r c : ℝ) : Prop :=
  ∀ R : CNF V, R.Sublist Φ → (R.length : ℝ) ≤ r → c * R.length ≤ R.vars.card

/-- Any `s ≤ r` clauses have at least `c s` boundary variables. -/
def CNF.BoundaryExpands (Φ : CNF V) (r c : ℝ) : Prop :=
  ∀ R : CNF V, R.Sublist Φ → (R.length : ℝ) ≤ r → c * R.length ≤ R.boundary.card

end ProofSystems

namespace Complexity

variable {ι β : Type}

/-- A tree that reads bits indexed by `ι` and has results in `β` at its leaves. -/
inductive DecisionTree (ι β : Type)
  | leaf (b : β)
  | query (i : ι) (next : Bool → DecisionTree ι β)

namespace DecisionTree

def eval : DecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | query i next, x => (next (x i)).eval x

/-- The largest number of queries on a path. -/
def depth : DecisionTree ι β → Nat
  | leaf _ => 0
  | query _ next => max (next false).depth (next true).depth + 1

/-- The number of leaves. -/
def size : DecisionTree ι β → Nat
  | leaf _ => 1
  | query _ next => (next false).size + (next true).size

end DecisionTree

/-- A decision tree of depth at most `d` computes `f`. -/
def HasDecisionTree (f : (ι → Bool) → β) (d : Nat) : Prop := ∃ T : DecisionTree ι β, T.depth ≤ d ∧ T.eval = f

end Complexity

/-! A bipartite graph is given by the neighbors `N i` of each left vertex `i`. The same data describe a hypergraph with edges
`N i`, or a system of constraints in which the constraint `i` has the variables `N i`. -/
noncomputable section

open Finset Classical

namespace Bipartite
variable {L R : Type*} (N : L → Finset R)

/-- The right vertices with a neighbor in `S`. -/
def neighbors (S : Finset L) : Finset R := S.biUnion N

/-- The right vertices with exactly one neighbor in `S`, also called the boundary of `S`. -/
def uniqueNeighbors (S : Finset L) : Finset R := {v ∈ neighbors N S | ∃! i, i ∈ S ∧ v ∈ N i}

/-- Every set `S` of at most `r` left vertices has at least `c |S|` neighbors. -/
def IsExpander (r c : ℝ) : Prop := ∀ S : Finset L, #S ≤ r → c * #S ≤ #(neighbors N S)

/-- Every set `S` of at most `r` left vertices has at least `c |S|` unique neighbors. -/
def IsBoundaryExpander (r c : ℝ) : Prop := ∀ S : Finset L, #S ≤ r → c * #S ≤ #(uniqueNeighbors N S)

end Bipartite

end
