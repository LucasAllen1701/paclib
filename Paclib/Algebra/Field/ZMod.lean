/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/google-deepmind/formal-conjectures (commit d3dbc6f), Apache 2.0:
Copyright 2025 The Formal Conjectures Authors.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.Field.ZMod`.

## From formal-conjectures

The lemmas marked "formal-conjectures" are adapted from formal-conjectures, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem ZMod.card_eq_pow_of_linearEquiv {p s : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (e : V ≃ₗ[ZMod p] Fin s → ZMod p) : Fintype.card V = p ^ s := by
  rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

open _root_.Finset in
/-- (formal-conjectures: `even_card_offDiag_filter_dist_eq`, there for `dist a b = d`) -/
theorem Finset.even_card_filter_offDiag {α : Type*} (s : Finset α) (r : α → α → Prop) [Std.Symm r]
    [DecidableRel r] : Even #{p ∈ s.offDiag | r p.1 p.2} := by
  have h_swap_mem (p : α × α) (hp : p ∈ {p ∈ s.offDiag | r p.1 p.2}) : p.swap ∈ {p ∈ s.offDiag | r p.1 p.2} := by
    obtain ⟨hp, hr⟩ := mem_filter.1 hp
    obtain ⟨h₁, h₂, h_ne⟩ := mem_offDiag.1 hp
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨h₂, h₁, h_ne.symm⟩, symm_of r hr⟩
  have h_sum_eq : ∑ _p ∈ s.offDiag with r _p.1 _p.2, (1 : ZMod 2) = 0 :=
    sum_involution (fun p _ => p.swap) (fun _ _ => by decide)
      (fun p hp _ h => (mem_offDiag.1 (mem_filter.1 hp).1).2.2 (congrArg Prod.snd h)) h_swap_mem fun p _ => p.swap_swap
  show Even #{p ∈ s.offDiag | r p.1 p.2}
  exact (ZMod.natCast_eq_zero_iff_even).1 (by simpa using h_sum_eq)

end Paclib
