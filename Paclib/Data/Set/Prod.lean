/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Set.Prod
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Set.Prod`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Set in
/-- (Tau Ceti: `Set.graphOn_const`) -/
theorem Set.graphOn_const {α β : Type*} (s : Set α) (b : β) :
    s.graphOn (Function.const α b) = s ×ˢ {b} := by
  ext ⟨x, y⟩
  simp [eq_comm]

open _root_.Function in
/-- (Tau Ceti: `Function.Pullback.ext`) -/
theorem Function.Pullback.ext {X Y Z : Type*} {f : X → Y} {g : Z → Y} {p q : f.Pullback g} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

end Paclib
