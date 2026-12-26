import CaseStudies.VPVNP.Anthropic
import CaseStudies.VPVNP.OpenAI
import Paclib.Computability.Circuit.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The circuits of the two VP ≠ VNP proofs, as one definition

Anthropic's `Statement.Computes` and OpenAI's `Valiant.Project.Computes` are both cases of
`Paclib.StraightLine`, over the ring of polynomials. They differ in three ways:

| | free | a gate on its own | gates |
|---|---|---|---|
| Anthropic | nothing | variables, constants | `+`, `*` |
| OpenAI | variables, constants | nothing | `+`, `-`, `*` |

So a variable or a constant costs one gate in the first and none in the second, and only the second
has subtraction. (They also store a circuit differently, as a function on `ℕ` and as a table on
`Fin s`. That makes no difference to what is computed.)

`openAI_of_anthropic` and `anthropic_of_openAI` go between the two: `s` gates of the first kind are `s`
gates of the second, and `s` gates of the second are at most `5 * s + 1` of the first. So the two
projects agree on which families of polynomials have circuits of polynomial size.
-/

namespace Paclib.VPVNP

open MvPolynomial

variable {R σ : Type*}

/-- A variable or a constant. -/
def IsInput [CommSemiring R] (p : MvPolynomial σ R) : Prop := (∃ i, X i = p) ∨ ∃ a, C a = p

/-- A sum or a product. -/
def AddMul [CommSemiring R] (a b c : MvPolynomial σ R) : Prop := c = a + b ∨ c = a * b

/-- A sum, a difference or a product. -/
def AddSubMul [CommRing R] (a b c : MvPolynomial σ R) : Prop := c = a + b ∨ c = a - b ∨ c = a * b

/-- OpenAI's circuits: inputs are free, and a gate adds, subtracts or multiplies. -/
theorem openAI_iff {F : Type*} [Field F] {s : ℕ} {p : MvPolynomial σ F} :
    OAI.Computability.VPVNP.Valiant.Project.Computes s p ↔
      StraightLine IsInput (fun _ => False) AddSubMul s p := by
  simp only [OAI.Computability.VPVNP.Valiant.Project.Computes, StraightLine, Available, IsInput, AddSubMul,
    false_or, or_assoc]

/-- Anthropic's circuits: nothing is free, inputs are gates, and the other gates add or multiply. -/
theorem anthropic_iff {R : Type*} {V : Type} [CommSemiring R] {s : ℕ} {p : MvPolynomial V R} :
    Statement.Computes p s ↔ StraightLine (fun _ => False) IsInput AddMul s p := by
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    refine ⟨fun i => l i, .inr ⟨⟨k, hk⟩, hk, rfl⟩, fun ⟨n, hn⟩ => ?_⟩
    have earlier {i : ℕ} (hi : i < n) : Available (fun _ => False) (fun i : Fin s => l i) n (l i) :=
      .inr ⟨⟨i, hi.trans hn⟩, hi, rfl⟩
    rcases hl n hn with ⟨i, e⟩ | ⟨a, e⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
    · exact .inl (.inl ⟨i, e.symm⟩)
    · exact .inl (.inr ⟨a, e.symm⟩)
    · exact .inr ⟨_, _, earlier hi, earlier hj, .inl e⟩
    · exact .inr ⟨_, _, earlier hi, earlier hj, .inr e⟩
  · rintro ⟨v, hout, hv⟩
    have val (j : Fin s) : (fun n => if h : n < s then v ⟨n, h⟩ else 0) j.val = v j := dite_eq_left j.isLt
    obtain ⟨k, hk, rfl⟩ := hout.resolve_left id
    refine ⟨fun n => if h : n < s then v ⟨n, h⟩ else 0, fun n hn => ?_, k, hk, val k⟩
    rw [val ⟨n, hn⟩]
    rcases hv ⟨n, hn⟩ with (⟨i, e⟩ | ⟨a, e⟩) | ⟨a, b, ha, hb, e⟩
    · exact .inl ⟨i, e.symm⟩
    · exact .inr (.inl ⟨a, e.symm⟩)
    · obtain ⟨i, hi, rfl⟩ := ha.resolve_left id
      obtain ⟨j, hj, rfl⟩ := hb.resolve_left id
      refine .inr (.inr (e.imp (fun e => ?_) fun e => ?_)) <;>
        exact ⟨i, hi, j, hj, by rw [val i, val j]; exact e⟩

/-- A circuit of Anthropic's kind is one of OpenAI's kind, with the same number of gates. -/
theorem openAI_of_anthropic {F : Type*} {V : Type} [Field F] {s : ℕ} {p : MvPolynomial V F}
    (h : Statement.Computes p s) : OAI.Computability.VPVNP.Valiant.Project.Computes s p := by
  refine openAI_iff.2 (StraightLine.leaf_of_gate (leaf := IsInput) (fun c hc => ?_)
    ((anthropic_iff.1 h).imp (fun _ => False.elim) (fun _ => id) fun _ _ _ => Or.imp id Or.inr))
  exact ⟨c, C 0, hc, .inr ⟨0, rfl⟩, .inl (by simp)⟩

/-- A circuit of OpenAI's kind with `s` gates gives one of Anthropic's kind with at most `5 * s + 1`: up to
two gates for the inputs of each gate, two more to turn `a - b` into `a + -1 * b`, and one if the output
is an input. -/
theorem anthropic_of_openAI {F : Type*} {V : Type} [Field F] {s : ℕ} {p : MvPolynomial V F}
    (h : OAI.Computability.VPVNP.Valiant.Project.Computes s p) : Statement.Computes p (5 * s + 1) := by
  classical
  obtain ⟨v, hout, hv⟩ := openAI_iff.1 h
  have hv' : ∀ i : Fin s, ∃ a b, Available IsInput v i a ∧ Available IsInput v i b ∧ AddSubMul a b (v i) :=
    fun i => (hv i).resolve_left id
  choose a b ha hb hab using hv'
  -- an input, or a constant in its place
  let inp (x : MvPolynomial V F) : MvPolynomial V F := if IsInput x then x else C 0
  have inp_spec (x) : (∃ i, inp x = X i) ∨ ∃ c, inp x = C c := by
    by_cases hx : IsInput x
    · simp only [inp, hx, ite_true]
      exact hx.imp (fun ⟨i, e⟩ => ⟨i, e.symm⟩) fun ⟨c, e⟩ => ⟨c, e.symm⟩
    · exact .inr ⟨0, by simp [inp, hx]⟩
  let l (q : ℕ) : MvPolynomial V F :=
    if h : q / 5 < s then
      match q % 5 with
      | 0 => inp (a ⟨q / 5, h⟩)
      | 1 => inp (b ⟨q / 5, h⟩)
      | 2 => C (-1)
      | 3 => C (-1) * b ⟨q / 5, h⟩
      | _ => v ⟨q / 5, h⟩
    else inp p
  have l0 (i : Fin s) : l (5 * i) = inp (a i) := by
    simp [l]
  have l1 (i : Fin s) : l (5 * i + 1) = inp (b i) := by
    simp [l, show (5 * i.val + 1) / 5 = i by omega, show (5 * i.val + 1) % 5 = 1 by omega]
  have l2 (i : Fin s) : l (5 * i + 2) = C (-1) := by
    simp [l, show (5 * i.val + 2) / 5 = i by omega, show (5 * i.val + 2) % 5 = 2 by omega]
  have l3 (i : Fin s) : l (5 * i + 3) = C (-1) * b i := by
    simp [l, show (5 * i.val + 3) / 5 = i by omega, show (5 * i.val + 3) % 5 = 3 by omega]
  have l4 (i : Fin s) : l (5 * i + 4) = v i := by
    simp [l, show (5 * i.val + 4) / 5 = i by omega, show (5 * i.val + 4) % 5 = 4 by omega]
  -- where the operands of gate `i` are
  have opA (i : Fin s) : ∃ q ≤ 5 * i.val, l q = a i := by
    rcases ha i with h | ⟨j, hj, e⟩
    · exact ⟨5 * i, le_rfl, by simp [l0, inp, h]⟩
    · exact ⟨5 * j + 4, by omega, by rw [l4, e]⟩
  have opB (i : Fin s) : ∃ q ≤ 5 * i.val + 1, l q = b i := by
    rcases hb i with h | ⟨j, hj, e⟩
    · exact ⟨5 * i + 1, le_rfl, by simp [l1, inp, h]⟩
    · exact ⟨5 * j + 4, by omega, by rw [l4, e]⟩
  have input {q : ℕ} (x) (e : l q = inp x) : (∃ i, l q = X i) ∨ (∃ c, l q = C c) := e ▸ inp_spec x
  refine ⟨l, fun q hq => ?_, ?_⟩
  · by_cases hs : q = 5 * s
    · have e : l q = inp p := by simp [l, hs]
      exact (input p e).imp id .inl
    · obtain ⟨i, r, hr, rfl⟩ : ∃ (i : Fin s) (r : ℕ), r < 5 ∧ q = 5 * i + r :=
        ⟨⟨q / 5, by omega⟩, q % 5, Nat.mod_lt _ (by omega), by simp; omega⟩
      obtain ⟨qa, hqa, ea⟩ := opA i
      obtain ⟨qb, hqb, eb⟩ := opB i
      interval_cases r
      · exact (input _ (l0 i)).imp id .inl
      · exact (input _ (l1 i)).imp id .inl
      · exact .inr (.inl ⟨-1, l2 i⟩)
      · exact .inr (.inr (.inr ⟨5 * i + 2, by omega, qb, by omega, by rw [l3, l2, eb]⟩))
      · rcases hab i with e | e | e
        · exact .inr (.inr (.inl ⟨qa, by omega, qb, by omega, by rw [l4, ea, eb, e]⟩))
        · exact .inr (.inr (.inl ⟨qa, by omega, 5 * i + 3, by omega, by
            rw [l4, l3, ea, e, sub_eq_add_neg, map_neg, map_one, neg_one_mul]⟩))
        · exact .inr (.inr (.inr ⟨qa, by omega, qb, by omega, by rw [l4, ea, eb, e]⟩))
  · rcases hout with h | ⟨j, _, e⟩
    · exact ⟨5 * s, by omega, by simp [l, inp, h]⟩
    · exact ⟨5 * j + 4, by omega, by rw [l4, e]⟩

end Paclib.VPVNP
