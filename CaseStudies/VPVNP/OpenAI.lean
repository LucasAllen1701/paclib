import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Circuits in OpenAI's proof of VP ≠ VNP

An excerpt of [openai/math](https://github.com/openai/math) at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache License 2.0), copied for the generalization tools
(docs/generalize.md): the definition `Valiant.Project.Computes` from
`lean/OAI/Computability/VPVNP/Valiant/ProjectModel.lean`. Changes: only this definition is kept, and
the imports are smaller.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Valiant.Project

/-- A table of `s` binary gates computes `p`. Variables and scalars are free, and the
output and later gates may reuse any previously available value. -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

end Valiant.Project

end VPVNP
end Computability
end OAI
