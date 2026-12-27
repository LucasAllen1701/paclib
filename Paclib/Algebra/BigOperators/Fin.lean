/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Algebra.BigOperators.Fin`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic ETH) -/
theorem List.length_flatten_ofFn {α : Type*} {n c : ℕ} {f : Fin n → List α} {i : Fin n} (hi : f i = [])
    (h : ∀ j, j ≠ i → (f j).length = c) : (List.ofFn f).flatten.length = (n - 1) * c := by
  have h_length_flatten_ofFn : (List.ofFn f).flatten.length = ∑ j, (f j).length :=
      by rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]; rfl
  have h_sum_erase_univ_length : ∑ j ∈ Finset.univ.erase i, (f j).length = (n - 1) * c := by
    rw [Finset.sum_congr rfl fun j hj =>
      h j (Finset.ne_of_mem_erase hj), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h_sum_erase_univ : ∑ j ∈ Finset.univ.erase i, (f j).length = ∑ j, (f j).length := Finset.sum_erase _ (by rw [hi]; rfl)
  show (List.ofFn f).flatten.length = (n - 1) * c
  exact h_length_flatten_ofFn.trans (h_sum_erase_univ.symm.trans h_sum_erase_univ_length)

end Paclib
