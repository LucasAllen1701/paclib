/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Ideal.Maximal`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- A semiring with a maximal ideal is nontrivial. (Stacks: `Ideal.IsMaximal.nontrivial`) -/
theorem Ideal.IsMaximal.nontrivial {R : Type*} [Semiring R] {m : Ideal R} (hm : m.IsMaximal) : Nontrivial R :=
  nontrivial_of_ne 0 1 fun h => hm.ne_top (m.eq_top_iff_one.2 (h ▸ m.zero_mem))

/-- A semiring is nontrivial if and only if it has a maximal ideal. (Stacks: `Ideal.nontrivial_iff_exists_maximal`) -/
theorem Ideal.nontrivial_iff_exists_isMaximal {R : Type*} [Semiring R] : Nontrivial R ↔ ∃ m : Ideal R, m.IsMaximal :=
  ⟨fun _ => Ideal.exists_maximal R, fun ⟨_, hm⟩ => Ideal.IsMaximal.nontrivial hm⟩

end Paclib
