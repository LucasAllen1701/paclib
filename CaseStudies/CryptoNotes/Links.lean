import CaseStudies.CryptoNotes.Original
import Mathlib.Data.Fin.VecNotation
import Paclib.Computability.Circuit.Derivation

/-!
# The circuits and proofs of the crypto-notes library, as derivations

The library defines a proof as a list of lines, for any rules of inference, and a Boolean circuit as a structure, for any
kind of gates. Both are cases of `Paclib.IsDerivation`:

* `derivation_iff`: its proofs, with the same rules;
* `mapInSize_iff`: its circuits, where a gate infers its value from the values that it reads. This holds for every kind of
  gates and any number of outputs.

With gates of at most two arguments and one output, its circuits are also a case of `Paclib.StraightLine`
(`inSize_binary_iff`), the definition behind the circuits of the two VP ≠ VNP proofs (`CaseStudies/VPVNP/Links.lean`).
-/

namespace Paclib.CryptoNotes

open Complexity

theorem derivation_iff {Line : Type} {Infers : List Line → Line → Prop} {l : List Line} :
    ProofSystems.Derivation Infers l ↔ IsDerivation Infers l := by
  constructor <;> intro h <;> induction h with
  | nil => exact .nil
  | cons _ hr hs ih => exact ih.cons hr hs

variable {ι κ : Type}

/-- An input bit or a constant. -/
def IsInput (f : (ι → Bool) → Bool) : Prop := (∃ i, f = fun x => x i) ∨ ∃ b, f = fun _ => b

/-- `c` is the value of a gate of the kind `B` that reads inputs, constants and the values `ps`. -/
def BoolInfers (B : GateSet) (ps : List ((ι → Bool) → Bool)) (c : (ι → Bool) → Bool) : Prop :=
  ∃ g, B g ∧ ∃ w : Fin g.arity → (ι → Bool) → Bool, (∀ a, IsInput (w a) ∨ w a ∈ ps) ∧ c = fun x => g.fn fun a => w a x

/-- The function on a wire. -/
def wire (C : Circuit ι κ) : Source ι C.size → (ι → Bool) → Bool
  | .input i, x => x i
  | .const b, _ => b
  | .gate j, x => C.value x j

theorem value_eq (C : Circuit ι κ) (x : ι → Bool) (j : Fin C.size) :
    C.value x j = (C.gate j).fn fun a => wire C (C.arg j a) x := by
  rw [Circuit.value]
  congr 1
  funext a
  split <;> simp_all [wire]

theorem eval_eq (C : Circuit ι κ) (x : ι → Bool) (k : κ) : C.eval x k = wire C (C.out k) x := by
  rw [Circuit.eval]
  split <;> simp_all [wire]

theorem wire_available (C : Circuit ι κ) (w : Source ι C.size) :
    IsInput (wire C w) ∨ ∃ j, w = .gate j ∧ (fun x => C.value x j) = wire C w :=
  match w with
  | .input i => .inl (.inl ⟨i, rfl⟩)
  | .const b => .inl (.inr ⟨b, rfl⟩)
  | .gate j => .inr ⟨j, rfl, rfl⟩

/-- The library's circuits are derivations, for every kind of gates. -/
theorem mapInSize_iff {B : GateSet} {F : (ι → Bool) → κ → Bool} {s : ℕ} : MapInSize B F s ↔
    ∃ l, IsDerivation (BoolInfers B) l ∧ l.length ≤ s ∧ ∀ k, IsInput (F · k) ∨ (F · k) ∈ l := by
  classical
  constructor
  · rintro ⟨C, hB, hs, rfl⟩
    refine ⟨(List.ofFn fun j x => C.value x j).reverse, isDerivation_reverse_ofFn.2 fun j => ?_, by simpa, fun k => ?_⟩
    · refine ⟨((List.finRange C.size).filter (· < j)).map fun i x => C.value x i,
        ⟨C.gate j, hB j, fun a => wire C (C.arg j a), fun a => ?_, funext fun x => value_eq C x j⟩, by simp⟩
      refine (wire_available C (C.arg j a)).imp id fun ⟨i, e, h⟩ => ?_
      exact List.mem_map.2 ⟨i, by simpa using C.acyclic j a i e, h⟩
    · rw [show (C.eval · k) = wire C (C.out k) from funext fun x => eval_eq C x k]
      exact (wire_available C (C.out k)).imp id fun ⟨i, _, h⟩ => by simpa using ⟨i, h⟩
  · rintro ⟨l, hl, hs, hout⟩
    obtain ⟨v, hv, hout⟩ := (exists_isDerivation_length (P := fun l => ∀ k, IsInput (F · k) ∨ (F · k) ∈ l)).1 ⟨l, hl, rfl, hout⟩
    choose ps hR hps using hv
    choose g hB w hw hval using hR
    -- the wire that carries a given function
    have source (f : (ι → Bool) → Bool) (p : Fin l.length → Prop) (h : IsInput f ∨ ∃ j, p j ∧ v j = f) :
        ∃ q : Source ι l.length, (∀ i, q = .gate i → p i) ∧
          ∀ x, f x = match q with | .input i => x i | .const b => b | .gate j => v j x := by
      rcases h with (⟨i, rfl⟩ | ⟨b, rfl⟩) | ⟨j, hj, rfl⟩
      · exact ⟨.input i, nofun, fun _ => rfl⟩
      · exact ⟨.const b, nofun, fun _ => rfl⟩
      · exact ⟨.gate j, fun i e => by cases e; exact hj, fun _ => rfl⟩
    choose arg acyclic harg using fun j a => source (w j a) (· < j) ((hw j a).imp id (hps j _))
    choose out _ hout using fun k => source (F · k) (fun _ => True) ((hout k).imp id fun h => by simpa using h)
    let C : Circuit ι κ := ⟨l.length, g, arg, out, acyclic⟩
    have val (j : Fin l.length) (x) : C.value x j = v j x := by
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        rw [value_eq, hval j]
        refine congrArg (g j).fn (funext fun a => ?_)
        rw [harg]
        change wire C (arg j a) x = _
        cases e : arg j a with
        | input | const => rfl
        | gate i => exact ih i (acyclic j a i e)
    refine ⟨C, hB, hs, funext fun x => funext fun k => ?_⟩
    rw [hout, eval_eq]
    change wire C (out k) x = _
    cases out k with
    | input | const => rfl
    | gate i => exact val i x

/-- `c` is a function of the values of `a` and `b`. -/
def IsBinaryGate (a b c : (ι → Bool) → Bool) : Prop := ∃ op : Bool → Bool → Bool, c = fun x => op (a x) (b x)

theorem boolInfers_binary_iff {ps : List ((ι → Bool) → Bool)} {c : (ι → Bool) → Bool} :
    BoolInfers .binary ps c ↔ GateInfers IsInput (fun _ => False) IsBinaryGate ps c := by
  have zero : IsInput fun _ : ι → Bool => false := .inr ⟨false, rfl⟩
  constructor
  · rintro ⟨⟨n, f⟩, hn, w, hw, rfl⟩
    have hn : n ≤ 2 := hn
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact .inr ⟨_, _, .inl zero, .inl zero, fun _ _ => f Fin.elim0, funext fun x => congrArg f (funext nofun)⟩
    · refine .inr ⟨_, _, hw 0, hw 0, fun a _ => f fun _ => a, funext fun x => congrArg f (funext fun i => ?_)⟩
      exact congrArg (w · x) (Subsingleton.elim i 0)
    · refine .inr ⟨_, _, hw 0, hw 1, fun a b => f ![a, b], funext fun x => congrArg f (funext fun i => ?_)⟩
      match i with
      | 0 | 1 => rfl
  · rintro (h | ⟨a, b, ha, hb, op, rfl⟩)
    · exact h.elim
    · refine ⟨⟨2, fun y => op (y 0) (y 1)⟩, Nat.le_refl 2, fun i => if i = 0 then a else b, fun i => ?_, rfl⟩
      match i with
      | 0 => exact ha
      | 1 => exact hb

/-- With gates of at most two arguments and one output, the library's circuits are straight-line computations. -/
theorem inSize_binary_iff {f : (ι → Bool) → Bool} {s : ℕ} :
    InSize .binary f s ↔ ∃ t ≤ s, StraightLine IsInput (fun _ => False) IsBinaryGate t f := by
  simp only [InSize, mapInSize_iff, straightLine_iff_isDerivation, forall_const]
  constructor
  · rintro ⟨l, h, hs, hf⟩
    exact ⟨_, hs, l, h.imp fun _ _ => boolInfers_binary_iff.1, rfl, hf⟩
  · rintro ⟨_, hs, l, h, rfl, hf⟩
    exact ⟨l, h.imp fun _ _ => boolInfers_binary_iff.2, hs, hf⟩

end Paclib.CryptoNotes
