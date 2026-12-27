/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2026 The Formal Conjectures Authors.
-/
import Mathlib.Data.Holor
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Holor`

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (formal-conjectures: `cprankMax1_singleton`) -/
theorem Holor.cprankMax1_singleton {α : Type} [MulOneClass α] {d : ℕ} (x : Holor α [d]) : Holor.CPRankMax1 x := by
  let y : Holor α [] := fun _ => 1
  have h_mul : x.mul y = x := by
    funext i
    exact (mul_one _).trans (congrArg x (Subtype.ext (by obtain ⟨_, hl⟩ := i; cases hl with | cons _ hl => cases hl; rfl)))
  show Holor.CPRankMax1 x
  exact h_mul ▸ .cons x y (.nil y)

/-- (formal-conjectures: `cprankMax_dropLast_prod`) -/
theorem Holor.cprankMax_prod_dropLast {α : Type} [Semiring α] : ∀ {ds : List ℕ} (x : Holor α ds), Holor.CPRankMax ds.dropLast.prod x
  | [], x => Holor.cprankMax_nil x
  | [_], x => Holor.cprankMax_1 (Holor.cprankMax1_singleton x)
  | d :: e :: ds, x => by
    have h_slice (i : {i // i ∈ Finset.range d}) : Holor.CPRankMax (e :: ds).dropLast.prod
        ((Holor.unitVec d i).mul (x.slice i (Finset.mem_range.1 i.2))) :=
      Holor.cprankMax_mul _ _ _ (Holor.cprankMax_prod_dropLast _)
    have h_sum := Holor.cprankMax_sum (Finset.range d).attach _ fun i _ => h_slice i
    show Holor.CPRankMax (d :: e :: ds).dropLast.prod x
    simpa only [Finset.card_attach, Finset.card_range, Holor.sum_unitVec_mul_slice, List.dropLast_cons_cons, List.prod_cons] using h_sum

/-- The rank is at most the product of all dimensions but the last. (formal-conjectures: `cprank_le_dropLast_prod`) -/
theorem Holor.cprank_le_prod_dropLast {α : Type} [Ring α] {ds : List ℕ} (x : Holor α ds) : x.cprank ≤ ds.dropLast.prod := by
  classical
  exact Nat.find_min' _ (Holor.cprankMax_prod_dropLast x)

end Paclib
