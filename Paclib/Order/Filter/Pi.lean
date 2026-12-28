/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Order.Filter.Pi
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.Pi`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter in
/-- (Tau Ceti: `Filter.HasBasis.pi_self_of_finite`) -/
theorem Filter.HasBasis.pi_self_of_finite {α κ ι : Type*} [Finite ι] {f : Filter α}
    {p : κ → Prop} {s : κ → Set α} (h : f.HasBasis p s) :
    (Filter.pi fun _ : ι => f).HasBasis p (fun k => Set.univ.pi fun _ => s k) := by
  exact h.pi_self.to_hasBasis
    (fun k hk => ⟨k.2, hk.2, fun x hx i _ => hx i trivial⟩)
    (fun k hk => ⟨(Set.univ, k), ⟨Set.finite_univ, hk⟩, subset_rfl⟩)

end Paclib
