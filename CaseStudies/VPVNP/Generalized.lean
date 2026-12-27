import CaseStudies.VPVNP.Anthropic
import Paclib.Tactic.Gen

/-!
# Anthropic's two circuit definitions, covered by one

Anthropic's proof states a circuit twice: `Statement.Computes` in the statement of the theorem, and
`Nc.Computes`, through `Nc.IsStep`, in the proof. `generalize_decl` finds that both are cases of one definition
(docs/generalize.md), and links them. Its rules ask for a lemma that holds for both, and it finds
`Nc.Computes.mono` and others.

It does not find a common definition with OpenAI's circuits, because those are written in another way: a table
on `Fin s` with free inputs, not a list with inputs as gates. That one is `Paclib.StraightLine`, written by hand
(`CaseStudies/VPVNP/Links.lean`).
-/

namespace Paclib.VPVNP

generalize_decl AnthropicComputes := Nc.Computes, Statement.Computes

-- both ways of writing it come back
example {F σ : Type*} [CommSemiring F] (p : MvPolynomial σ F) (s : ℕ) :
    Nc.Computes p s ↔ AnthropicComputes σ F s p := AnthropicComputes.computes_iff p s

example {R : Type*} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) :
    Statement.Computes f s ↔ AnthropicComputes V R s f := AnthropicComputes.computes_iff_2 f s

-- so a lemma about one is a lemma about the other
theorem _root_.Statement.Computes.mono {R : Type*} {V : Type} [CommSemiring R] {f : MvPolynomial V R} {s t : ℕ}
    (h : Statement.Computes f s) (hst : s ≤ t) : Statement.Computes f t :=
  (AnthropicComputes.computes_iff_2 f t).2 <| (AnthropicComputes.computes_iff f t).1 <|
    Nc.Computes.mono ((AnthropicComputes.computes_iff f s).2 ((AnthropicComputes.computes_iff_2 f s).1 h)) hst

end Paclib.VPVNP
