/-
Copied from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0:
`lean/shared/Shared/Complexity/Definitions/Circuit.lean` (its first part, and the gate set `binary`) and
`lean/shared/Shared/ProofSystems/Derivation.lean` (the definition of a derivation). Nothing was changed inside a definition.
-/

/-!
# Circuits and proofs in the crypto-notes library
-/

namespace Complexity

/-- A gate is a Boolean function of some number of arguments. -/
structure Gate where
  arity : Nat
  fn : (Fin arity → Bool) → Bool

/-- Where a wire comes from, in a circuit with inputs `ι` and `s` gates. -/
inductive Source (ι : Type) (s : Nat)
  | input (i : ι)
  | const (b : Bool)
  | gate (j : Fin s)

/-- A circuit with inputs indexed by `ι` and outputs indexed by `κ`. A gate may read only earlier gates. -/
structure Circuit (ι κ : Type) where
  size : Nat
  gate : Fin size → Gate
  arg : (j : Fin size) → Fin (gate j).arity → Source ι size
  out : κ → Source ι size
  acyclic : ∀ j a i, arg j a = .gate i → i < j

/-- A kind of gates. -/
abbrev GateSet := Gate → Prop

namespace Circuit

variable {ι κ : Type}

/-- The value of the gate `j` on the input `x`. -/
def value (C : Circuit ι κ) (x : ι → Bool) (j : Fin C.size) : Bool :=
  (C.gate j).fn fun a =>
    match _h : C.arg j a with
    | .input i => x i
    | .const b => b
    | .gate i => C.value x i
termination_by j.val
decreasing_by exact C.acyclic j a i _h

/-- The outputs on the input `x`. -/
def eval (C : Circuit ι κ) (x : ι → Bool) (k : κ) : Bool :=
  match C.out k with
  | .input i => x i
  | .const b => b
  | .gate j => C.value x j

/-- All gates are of the kind `B`. -/
def Over (C : Circuit ι κ) (B : GateSet) : Prop := ∀ j, B (C.gate j)

end Circuit

section
variable {ι κ : Type}

/-- A circuit of at most `s` gates of the kind `B` computes the map `F`. -/
def MapInSize (B : GateSet) (F : (ι → Bool) → κ → Bool) (s : Nat) : Prop :=
  ∃ C : Circuit ι κ, C.Over B ∧ C.size ≤ s ∧ C.eval = F

/-- `MapInSize` for a single output. -/
def InSize (B : GateSet) (f : (ι → Bool) → Bool) (s : Nat) : Prop := MapInSize B (fun x (_ : Unit) => f x) s

end

/-- The full binary basis `B₂`: all functions of at most two arguments. -/
def GateSet.binary : GateSet := fun g => g.arity ≤ 2

end Complexity

namespace ProofSystems

variable {Line : Type}

/-- A list of lines, newest first, each of which is inferred from earlier ones. A line may serve as a premise any number
of times, so derivations are dag-like. -/
inductive Derivation (Infers : List Line → Line → Prop) : List Line → Prop
  | nil : Derivation Infers []
  | cons {earlier premises line} : Derivation Infers earlier → Infers premises line → premises ⊆ earlier →
      Derivation Infers (line :: earlier)

end ProofSystems
