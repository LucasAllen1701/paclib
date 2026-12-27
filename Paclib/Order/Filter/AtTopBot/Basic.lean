/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Ching-Tsun Chou.
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.AtTopBot.Basic`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter in
/-- (CSLib: `frequently_iff_strictMono`) -/
theorem Filter.frequently_atTop_iff_exists_strictMono {p : ℕ → Prop} :
    (∃ᶠ n in atTop, p n) ↔ ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, p (f n) :=
  ⟨extraction_of_frequently_atTop, fun ⟨_, hf, hp⟩ => hf.tendsto_atTop.frequently (Frequently.of_forall hp)⟩

end Paclib
