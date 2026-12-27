/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Samuel Schlesinger.
-/
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Probability.ProbabilityMassFunction.Monad`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (CSLib: `bind_pair_apply`) -/
theorem PMF.bind_bind_pure_prodMk_prodMk {α β : Type*} (p : PMF α) (f : α → PMF β) (a : α) (b : β) :
    (p.bind fun a' => (f a').bind fun b' => PMF.pure (a', b')) (a, b) = p a * f a b := by
  have h_self : ((f a).bind fun b' => PMF.pure (a, b')) (a, b) = f a b := by
    rw [PMF.bind_apply, tsum_eq_single b fun b' hb' => by simp [PMF.pure_apply, hb'.symm]]; simp
  have h_ne (a' : α) (ha' : a' ≠ a) : ((f a').bind fun b' => PMF.pure (a', b')) (a, b) = 0 := by simp [PMF.pure_apply, ha'.symm]
  show (p.bind fun a' => (f a').bind fun b' => PMF.pure (a', b')) (a, b) = p a * f a b
  rw [PMF.bind_apply, tsum_eq_single a (fun a' ha' => by rw [h_ne a' ha', mul_zero]), h_self]

/-- (CSLib: `bind_pair_tsum_fst`) -/
theorem PMF.tsum_bind_bind_pure_prodMk_prodMk {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β) :
    ∑' a, (p.bind fun a' => (f a').bind fun b' => PMF.pure (a', b')) (a, b) = (p.bind f) b := by
  simp_rw [PMF.bind_bind_pure_prodMk_prodMk, PMF.bind_apply]

end Paclib
