import CaseStudies.VPVNP.Anthropic
import CaseStudies.VPVNP.OpenAI
import Paclib.Tactic.Gen

/-!
# The two circuit definitions, generalized by the tool

Everything named `General…` or `…_gen` here is written by `generalize_decl` (docs/generalize.md). The
type of polynomials, its operations, the variables and the constants become variables, in both
projects' definitions of a circuit and in Anthropic's lemmas about them.

* A definition gets its old form back by `rfl` (`GeneralComputes.eq_old`).
* A lemma gets the properties its proof uses. `Computes.mono` and `Computes.join` use none, so they hold
  for any two operations on any type. `Computes.map` asks that the map respects `+`, `*`, the variables and
  the constants.

The one definition that covers both projects is `Paclib.StraightLine`. It was written by hand, after
reading these (`CaseStudies/VPVNP/Links.lean`).
-/

open MvPolynomial

/-! ## Anthropic's -/

namespace Nc

generalize_decl GeneralIsStep := IsStep over (P := MvPolynomial _ _),
  (add := (· + · : MvPolynomial _ _ → _ → _)), (mul := (· * · : MvPolynomial _ _ → _ → _)), (X := MvPolynomial.X), (C := ⇑MvPolynomial.C)

generalize_decl GeneralComputes := Computes over (P := MvPolynomial _ _),
  (add := (· + · : MvPolynomial _ _ → _ → _)), (mul := (· * · : MvPolynomial _ _ → _ → _)), (X := MvPolynomial.X), (C := ⇑MvPolynomial.C)

generalize_decl Computes.mono_gen := Computes.mono over (P := MvPolynomial _ _),
  (add := (· + · : MvPolynomial _ _ → _ → _)), (mul := (· * · : MvPolynomial _ _ → _ → _)), (X := MvPolynomial.X), (C := ⇑MvPolynomial.C)

generalize_decl Computes.join_gen := Computes.join over (P := MvPolynomial _ _),
  (add := (· + · : MvPolynomial _ _ → _ → _)), (mul := (· * · : MvPolynomial _ _ → _ → _)), (X := MvPolynomial.X), (C := ⇑MvPolynomial.C)

generalize_decl Computes.map_gen := Computes.map over (P := MvPolynomial _ _),
  (add := (· + · : MvPolynomial _ _ → _ → _)), (mul := (· * · : MvPolynomial _ _ → _ → _)), (X := MvPolynomial.X), (C := ⇑MvPolynomial.C)

-- what the tool wrote, in full: `add` and `mul` are any two functions
example {P F X : Type*} [CommSemiring F] (add mul : P → P → P) (C : F → P) (x : X → P) {p : P} {s t : ℕ}
    (h : GeneralComputes P add mul C x p s) (hst : s ≤ t) : GeneralComputes P add mul C x p t :=
  Computes.mono_gen P add mul C x h hst

example {P F X : Type*} (add mul : P → P → P) (C : F → P) (x : X → P) {p q r : P} {s t : ℕ}
    (hp : GeneralComputes P add mul C x p s) (hq : GeneralComputes P add mul C x q t)
    (hr : r = add p q ∨ r = mul p q) : GeneralComputes P add mul C x r (s + t + 1) :=
  Computes.join_gen P add mul C x hp hq hr

example {P Q F K X : Type*} [CommSemiring F] [CommSemiring K] (add mul : P → P → P) (add' mul' : Q → Q → Q)
    (C : F → P) (C' : K → Q) (x : X → P) (x' : X → Q) (f : P → Q) (φ : F →+* K)
    (hadd : ∀ a b, f (add a b) = add' (f a) (f b)) (hmul : ∀ a b, f (mul a b) = mul' (f a) (f b))
    (hx : ∀ i, f (x i) = x' i) (hC : ∀ a, f (C a) = C' (φ a)) {p : P} {s : ℕ}
    (h : GeneralComputes P add mul C x p s) : GeneralComputes Q add' mul' C' x' (f p) s :=
  Computes.map_gen P add mul Q add' mul' f hadd hmul C x x' hx C' φ hC h

end Nc

/-! ## OpenAI's -/

namespace OAI.Computability.VPVNP.Valiant.Project

generalize_decl GeneralComputes := Computes over (P := MvPolynomial _ _),
  (add := (· + · : MvPolynomial _ _ → _ → _)), (mul := (· * · : MvPolynomial _ _ → _ → _)),
  (sub := (· - · : MvPolynomial _ _ → _ → _)), (X := MvPolynomial.X), (C := ⇑MvPolynomial.C)

example {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) :
    Computes s p = GeneralComputes _ (· + ·) (· * ·) (· - ·) C X s p := rfl

end OAI.Computability.VPVNP.Valiant.Project
