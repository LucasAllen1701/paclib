/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.GroupTheory.Perm.Sign

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.GroupTheory.Perm.Sign`.
-/

namespace Paclib

open _root_.Equiv MulAction

/-- The adjacent transpositions generate the symmetric group. (crypto-notes: `Equiv.Perm.adjacent_induction`) -/
@[elab_as_elim] theorem Equiv.Perm.adjacent_induction {n : ℕ} {motive : Perm (Fin n) → Prop} (g : Perm (Fin n)) (one : motive 1)
    (adjacent : ∀ i j : Fin n, i.val + 1 = j → motive (swap i j))
    (mul : ∀ g h, motive g → motive h → motive (g * h)) : motive g := by
  have h_zero (motive : Perm (Fin 0) → Prop) (g : Perm (Fin 0)) (one : motive 1) : motive g := Subsingleton.elim 1 g ▸ one
  have h_succ (n : ℕ) (motive : Perm (Fin (n + 1)) → Prop) (g : Perm (Fin (n + 1))) (one : motive 1)
      (adjacent : ∀ i j : Fin (n + 1), i.val + 1 = j → motive (swap i j))
      (mul : ∀ g h, motive g → motive h → motive (g * h)) : motive g :=
    Submonoid.dense_induction _ (Perm.mclosure_swap_castSucc_succ n) (by rintro _ ⟨i, rfl⟩; exact adjacent _ _ rfl) one mul g
  show motive g
  obtain _ | n := n
  · exact h_zero motive g one
  · exact h_succ n motive g one adjacent mul

end Paclib
