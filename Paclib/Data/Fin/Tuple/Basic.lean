/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2026 Christian Reitwiessner.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Paclib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.Data.Fin.Tuple.Basic`.

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

/-- Two functions on `Fin (m + n)` are equal if they agree on the first `m` places and on the last `n`. -/
theorem Fin.funext_castAdd_natAdd {m n : ℕ} {α : Fin (m + n) → Sort*} {f g : (i : Fin (m + n)) → α i}
    (h : ∀ i, f (Fin.castAdd n i) = g (Fin.castAdd n i)) (h' : ∀ i, f (Fin.natAdd m i) = g (Fin.natAdd m i)) : f = g :=
  funext fun i => Fin.addCases h h' i

/-- (A5: found 4 times in OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem Fin.update_append_castAdd {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (i : Fin m) (x : α) :
    Function.update (Fin.append f g) (Fin.castAdd n i) x = Fin.append (Function.update f i x) g := by
  have h_update_append_castAdd_castAdd : ∀ j, Function.update (Fin.append f g) (Fin.castAdd n i) x (Fin.castAdd n j) =
      Fin.append (Function.update f i x) g (Fin.castAdd n j) :=
    fun j => by simp [Function.update_apply]
  have h_update_append_castAdd_natAdd : ∀ j, Function.update (Fin.append f g) (Fin.castAdd n i) x (Fin.natAdd m j) =
      Fin.append (Function.update f i x) g (Fin.natAdd m j) :=
    fun j => by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_right, Fin.append_right]
  show Function.update (Fin.append f g) (Fin.castAdd n i) x = Fin.append (Function.update f i x) g
  exact Fin.funext_castAdd_natAdd h_update_append_castAdd_castAdd h_update_append_castAdd_natAdd

/-- (A5: found 4 times in OpenAI SAT, OpenAI VP ≠ VNP) -/
theorem Fin.update_append_natAdd {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (i : Fin n) (x : α) :
    Function.update (Fin.append f g) (Fin.natAdd m i) x = Fin.append f (Function.update g i x) := by
  have h_update_append_natAdd_castAdd : ∀ j, Function.update (Fin.append f g) (Fin.natAdd m i) x (Fin.castAdd n j) =
      Fin.append f (Function.update g i x) (Fin.castAdd n j) :=
    fun j => by rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)), Fin.append_left, Fin.append_left]
  have h_update_append_natAdd_natAdd : ∀ j, Function.update (Fin.append f g) (Fin.natAdd m i) x (Fin.natAdd m j) =
      Fin.append f (Function.update g i x) (Fin.natAdd m j) :=
    fun j => by simp [Function.update_apply]
  show Function.update (Fin.append f g) (Fin.natAdd m i) x = Fin.append f (Function.update g i x)
  exact Fin.funext_castAdd_natAdd h_update_append_natAdd_castAdd h_update_append_natAdd_natAdd

/-- (CSLib: `castAdd_ne_natAdd`) -/
theorem Fin.castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j :=
  Fin.ne_of_lt ((Fin.castAdd_lt n i).trans_le (Nat.le_add_right m j))

/-- (CSLib: `comp_append`) -/
theorem Fin.comp_append {α β : Type*} {m n : ℕ} (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) :=
  Fin.funext_castAdd_natAdd (fun _ => by simp) fun _ => by simp

open _root_.Fin in
/-- Two insertions commute, with the positions adjusted.
(Tau Ceti: `Fin.insertNth_insertNth`) -/
theorem Fin.insertNth_insertNth {n : ℕ} {β : Sort*} (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : β)
    (x : Fin n → β) :
    @insertNth _ (fun _ => β) i a (@insertNth _ (fun _ => β) j b x) =
      @insertNth _ (fun _ => β) (i.succAbove j) b
        (@insertNth _ (fun _ => β) (j.predAbove i) a x) := by
  have h_apply_same : (i.insertNth a (j.insertNth b x : Fin (n + 1) → β) : Fin (n + 2) → β) ((i.succAbove j).succAbove (j.predAbove i)) =
      ((j.predAbove i).insertNth a x : Fin (n + 1) → β) (j.predAbove i) := by
    rw [succAbove_succAbove_predAbove, insertNth_apply_same, insertNth_apply_same]
  have h_apply_succAbove (k : Fin n) :
      (i.insertNth a (j.insertNth b x : Fin (n + 1) → β) : Fin (n + 2) → β) ((i.succAbove j).succAbove ((j.predAbove i).succAbove k)) =
        ((j.predAbove i).insertNth a x : Fin (n + 1) → β) ((j.predAbove i).succAbove k) := by
    rw [succAbove_succAbove_succAbove_predAbove, insertNth_apply_succAbove, insertNth_apply_succAbove, insertNth_apply_succAbove]
  show @insertNth _ (fun _ => β) i a (@insertNth _ (fun _ => β) j b x) =
      @insertNth _ (fun _ => β) (i.succAbove j) b (@insertNth _ (fun _ => β) (j.predAbove i) a x)
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  rcases eq_self_or_eq_succAbove (j.predAbove i) k with rfl | ⟨k, rfl⟩
  · exact h_apply_same
  · exact h_apply_succAbove k

open _root_.Fin in
/-- Inserting into the first of two joined tuples.
(Tau Ceti: `Fin.insertNth_append_castAdd`) -/
theorem Fin.insertNth_cast_castAdd_append {n m : ℕ} {β : Sort*} (i : Fin (n + 1)) (a : β)
    (x : Fin n → β) (y : Fin m → β) :
    (Fin.cast (by omega : (n + 1) + m = (n + m) + 1) (i.castAdd m)).insertNth a
        (append x y) =
      append (i.insertNth a x) y ∘ Fin.cast (by omega) := by
  have h_val_succAbove : ∀ {n : ℕ} (p : Fin (n + 1)) (i : Fin n), (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 :=
    fun p i => apply_ite Fin.val _ _ _
  have h_cast_succAbove_castAdd (k : Fin n) : Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
      ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.castAdd m)) = (i.succAbove k).castAdd m := by
    ext
    simp only [val_cast, h_val_succAbove, val_castAdd]
  have h_not_lt (k : Fin m) : ¬n + (k : ℕ) < i := by
    omega
  have h_cast_succAbove_natAdd (k : Fin m) : Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
      ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.natAdd n)) = k.natAdd (n + 1) := by
    ext
    simp only [val_cast, h_val_succAbove, val_castAdd, val_natAdd, h_not_lt k, ite_false]
    omega
  have h_apply_castAdd (k : Fin n) : append (i.insertNth a x : Fin (n + 1) → β) y (Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
      ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.castAdd m))) = append x y (k.castAdd m) := by
    rw [h_cast_succAbove_castAdd, append_left, append_left, insertNth_apply_succAbove]
  have h_apply_natAdd (k : Fin m) : append (i.insertNth a x : Fin (n + 1) → β) y (Fin.cast (by omega : (n + m) + 1 = (n + 1) + m)
      ((Fin.cast (by omega) (i.castAdd m)).succAbove (k.natAdd n))) = append x y (k.natAdd n) := by
    rw [h_cast_succAbove_natAdd, append_right, append_right]
  show (Fin.cast (by omega : (n + 1) + m = (n + m) + 1) (i.castAdd m)).insertNth a (append x y) =
      append (i.insertNth a x) y ∘ Fin.cast (by omega)
  symm
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  induction k using addCases with
  | left k => exact h_apply_castAdd k
  | right k => exact h_apply_natAdd k

open _root_.Fin in
/-- Inserting into the second of two joined tuples.
(Tau Ceti: `Fin.insertNth_append_natAdd`) -/
theorem Fin.insertNth_natAdd_append {n m : ℕ} {β : Sort*} (i : Fin (m + 1)) (a : β)
    (x : Fin n → β) (y : Fin m → β) :
    (i.natAdd n).insertNth a (append x y) = append x (i.insertNth a y) := by
  have h_apply_castAdd (k : Fin n) :
      append x (i.insertNth a y : Fin (m + 1) → β) ((i.natAdd n).succAbove (k.castAdd m)) = append x y (k.castAdd m) := by
    rw [succAbove_natAdd_castAdd, append_left, append_left]
  have h_apply_natAdd (k : Fin m) :
      append x (i.insertNth a y : Fin (m + 1) → β) ((i.natAdd n).succAbove (k.natAdd n)) = append x y (k.natAdd n) := by
    rw [succAbove_natAdd_natAdd, append_right, append_right, insertNth_apply_succAbove]
  show (i.natAdd n).insertNth a (append x y) = append x (i.insertNth a y)
  symm
  rw [eq_insertNth_iff]
  refine ⟨by simp, ?_⟩
  funext k
  induction k using addCases with
  | left k => exact h_apply_castAdd k
  | right k => exact h_apply_natAdd k

open _root_.Fin in
/-- After an insertion at `k.castSucc`, the entry at `k.succ` is the old entry at `k`.
(Tau Ceti: `Fin.insertNth_castSucc_apply_succ`) -/
theorem Fin.insertNth_castSucc_succ {m : ℕ} {α : Sort*} (k : Fin m) (u : α) (y : Fin m → α) :
    (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ = y k := by
  rw [← succAbove_castSucc_self, insertNth_apply_succAbove]

open _root_.Fin in
/-- After an insertion at `k.succ`, the entry at `k.castSucc` is the old entry at `k`.
(Tau Ceti: `Fin.insertNth_succ_apply_castSucc`) -/
theorem Fin.insertNth_succ_castSucc {m : ℕ} {α : Sort*} (k : Fin m) (v : α) (y : Fin m → α) :
    (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc = y k := by
  rw [← succAbove_succ_self, insertNth_apply_succAbove]

open _root_.Fin in
/-- Two neighbouring entries can be set in either order: insert one, then overwrite the other.
(Tau Ceti: `Fin.update_insertNth_castSucc`) -/
theorem Fin.update_insertNth_castSucc_succ {m : ℕ} {α : Sort*} (k : Fin m) (y : Fin m → α) (u v : α) :
    Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v =
      Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u := by
  have h_ne : k.castSucc ≠ k.succ := castSucc_lt_succ.ne
  have h_of_lt (l : Fin (m + 1)) (h : l < k.castSucc) :
      Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v l =
        Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u l := by
    rw [Function.update_of_ne (h.trans castSucc_lt_succ).ne, Function.update_of_ne h.ne,
      insertNth_apply_below h, insertNth_apply_below (h.trans castSucc_lt_succ)]
    simp
  have h_castSucc :
      Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v k.castSucc =
        Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u k.castSucc := by
    simp [h_ne]
  have h_succ :
      Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v k.succ =
        Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u k.succ := by
    simp [h_ne.symm]
  have h_of_gt (l : Fin (m + 1)) (h : k.castSucc < l) (h' : k.succ < l) :
      Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v l =
        Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u l := by
    rw [Function.update_of_ne h'.ne', Function.update_of_ne h.ne', insertNth_apply_above h, insertNth_apply_above h']
    simp
  show Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v =
      Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u
  ext l
  rcases lt_trichotomy l k.castSucc with h | rfl | h
  · exact h_of_lt l h
  · exact h_castSucc
  rcases eq_or_lt_of_le (castSucc_lt_iff_succ_le.1 h) with rfl | h'
  · exact h_succ
  · exact h_of_gt l h h'

open _root_.Fin in
/-- An insertion after the start keeps the first entry.
(Tau Ceti: `Fin.insertNth_apply_zero_of_ne_zero`) -/
theorem Fin.insertNth_zero_of_ne_zero {β : Type*} {n : ℕ} {p : Fin (n + 2)} (hp : p ≠ 0)
    (v : β) (x : Fin (n + 1) → β) : insertNth (α := fun _ => β) p v x 0 = x 0 := by
  rw [← succAbove_ne_zero_zero hp, insertNth_apply_succAbove]

open _root_.Fin in
/-- An insertion before the end keeps the last entry.
(Tau Ceti: `Fin.insertNth_apply_last_of_ne_last`) -/
theorem Fin.insertNth_last_of_ne_last {β : Type*} {n : ℕ} {p : Fin (n + 2)}
    (hp : p ≠ last (n + 1)) (v : β) (x : Fin (n + 1) → β) :
    insertNth (α := fun _ => β) p v x (last (n + 1)) = x (last n) := by
  rw [← succAbove_ne_last_last hp, insertNth_apply_succAbove]

open _root_.Fin in
/-- Swapping two of the old entries of `Fin.snoc c z`.
(Tau Ceti: `Fin.snoc_comp_swap_castSucc`) -/
theorem Fin.snoc_comp_swap_castSucc {α : Sort*} {n : ℕ} (c : Fin n → α) (z : α) (j k : Fin n) :
    snoc c z ∘ Equiv.swap j.castSucc k.castSucc = snoc (c ∘ Equiv.swap j k) z := by
  have h_apply_last : (snoc c z : Fin (n + 1) → α) (Equiv.swap j.castSucc k.castSucc (last n)) =
      (snoc (c ∘ Equiv.swap j k) z : Fin (n + 1) → α) (last n) := by
    rw [Equiv.swap_apply_of_ne_of_ne (castSucc_lt_last j).ne' (castSucc_lt_last k).ne', snoc_last, snoc_last]
  have h_apply_castSucc (i : Fin n) : (snoc c z : Fin (n + 1) → α) (Equiv.swap j.castSucc k.castSucc i.castSucc) =
      (snoc (c ∘ Equiv.swap j k) z : Fin (n + 1) → α) i.castSucc := by
    rw [← (castSucc_injective n).map_swap j k i, snoc_castSucc, snoc_castSucc, Function.comp_apply]
  show snoc c z ∘ Equiv.swap j.castSucc k.castSucc = snoc (c ∘ Equiv.swap j k) z
  funext i
  exact lastCases h_apply_last h_apply_castSucc i

open _root_.Fin in
/-- Dropping the first entry and adding a last one commute.
(Tau Ceti: `Fin.tail_snoc`) -/
theorem Fin.tail_snoc {α : Sort*} {n : ℕ} (a : Fin (n + 1) → α) (x : α) :
    tail (snoc a x : Fin (n + 2) → α) = snoc (tail a) x := by
  conv_lhs => rw [← cons_self_tail a, ← cons_snoc_eq_snoc_cons, tail_cons]

open _root_.Fin in
/-- Swapping two entries in the first of two joined tuples.
(Tau Ceti: `Fin.append_comp_swap_castAdd`) -/
theorem Fin.append_comp_swap_castAdd {m : ℕ} {α : Sort*} {n : ℕ} (u : Fin m → α) (v : Fin n → α) (j k : Fin m) :
    append u v ∘ Equiv.swap (castAdd n j) (castAdd n k) = append (u ∘ Equiv.swap j k) v := by
  have h_ne (i : Fin n) (j : Fin m) : natAdd m i ≠ castAdd n j := ne_of_val_ne (by simp only [val_castAdd, val_natAdd]; omega)
  have h_apply_castAdd (i : Fin m) :
      append u v (Equiv.swap (castAdd n j) (castAdd n k) (castAdd n i)) = append (u ∘ Equiv.swap j k) v (castAdd n i) := by
    rw [← (castAdd_injective m n).map_swap j k i, append_left, append_left, Function.comp_apply]
  have h_apply_natAdd (i : Fin n) :
      append u v (Equiv.swap (castAdd n j) (castAdd n k) (natAdd m i)) = append (u ∘ Equiv.swap j k) v (natAdd m i) := by
    rw [Equiv.swap_apply_of_ne_of_ne (h_ne i j) (h_ne i k), append_right, append_right]
  show append u v ∘ Equiv.swap (castAdd n j) (castAdd n k) = append (u ∘ Equiv.swap j k) v
  exact Fin.funext_castAdd_natAdd h_apply_castAdd h_apply_natAdd

open _root_.Fin in
/-- Swapping two entries in the second of two joined tuples.
(Tau Ceti: `Fin.append_comp_swap_natAdd`) -/
theorem Fin.append_comp_swap_natAdd {m : ℕ} {α : Sort*} {n : ℕ} (u : Fin m → α) (v : Fin n → α) (j k : Fin n) :
    append u v ∘ Equiv.swap (natAdd m j) (natAdd m k) = append u (v ∘ Equiv.swap j k) := by
  have h_ne (i : Fin m) (j : Fin n) : castAdd n i ≠ natAdd m j := ne_of_val_ne (by simp only [val_castAdd, val_natAdd]; omega)
  have h_apply_castAdd (i : Fin m) :
      append u v (Equiv.swap (natAdd m j) (natAdd m k) (castAdd n i)) = append u (v ∘ Equiv.swap j k) (castAdd n i) := by
    rw [Equiv.swap_apply_of_ne_of_ne (h_ne i j) (h_ne i k), append_left, append_left]
  have h_apply_natAdd (i : Fin n) :
      append u v (Equiv.swap (natAdd m j) (natAdd m k) (natAdd m i)) = append u (v ∘ Equiv.swap j k) (natAdd m i) := by
    rw [← (natAdd_injective n m).map_swap j k i, append_right, append_right, Function.comp_apply]
  show append u v ∘ Equiv.swap (natAdd m j) (natAdd m k) = append u (v ∘ Equiv.swap j k)
  exact Fin.funext_castAdd_natAdd h_apply_castAdd h_apply_natAdd

open _root_.Fin in
/-- Contracting after the first entry and dropping the first entry commute.
(Tau Ceti: `Fin.tail_contractNth_succ`) -/
theorem Fin.tail_contractNth_succ {α : Sort*} {n : ℕ} (op : α → α → α) (j : Fin (n + 1)) (a : Fin (n + 2) → α) :
    tail (contractNth j.succ op a) = contractNth j op (tail a) := by
  funext k
  simp only [tail, contractNth, val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff,
    succ_castSucc]

open _root_.Fin in
/-- Contracting the first two entries of `Fin.cons x a`.
(Tau Ceti: `Fin.contractNth_zero_cons`) -/
theorem Fin.contractNth_zero_cons {α : Sort*} {n : ℕ} (op : α → α → α) (x : α) (a : Fin (n + 1) → α) :
    contractNth 0 op (cons x a) = cons (op x (a 0)) (tail a) := by
  funext k
  cases k using Fin.cases with
  | zero => rfl
  | succ k => rfl

open _root_.Fin in
/-- Contracting `Fin.cons x a` after its first entry contracts `a`.
(Tau Ceti: `Fin.contractNth_succ_cons`) -/
theorem Fin.contractNth_succ_cons {α : Sort*} {n : ℕ} (op : α → α → α) (j : Fin (n + 1)) (x : α) (a : Fin (n + 1) → α) :
    contractNth j.succ op (cons x a) = cons x (contractNth j op a) := by
  rw [← cons_self_tail (contractNth j.succ op (cons x a)), tail_contractNth_succ, tail_cons,
    contractNth_apply_of_lt _ _ _ _ (Nat.succ_pos _), castSucc_zero, cons_zero]

open _root_.Fin in
/-- Contracting at the last position, which has no successor, drops the last entry.
(Tau Ceti: `Fin.contractNth_last`) -/
theorem Fin.contractNth_last {α : Sort*} {n : ℕ} (op : α → α → α) (a : Fin (n + 1) → α) : contractNth (last n) op a = init a := by
  funext k
  rw [contractNth_apply_of_lt _ _ _ _ (by simp), init]

open _root_.Fin in
/-- Contracting `Fin.snoc a x` before its last entry contracts `a`.
(Tau Ceti: `Fin.contractNth_castSucc_castSucc_snoc`) -/
theorem Fin.contractNth_castSucc_castSucc_snoc {α : Sort*} {n : ℕ} (op : α → α → α) (j : Fin n) (a : Fin (n + 1) → α) (x : α) :
    contractNth j.castSucc.castSucc op (snoc a x) = snoc (contractNth j.castSucc op a) x := by
  rw [← snoc_init_self (contractNth j.castSucc.castSucc op (snoc a x)),
    show init (contractNth j.castSucc.castSucc op (snoc a x)) =
      contractNth j.castSucc op (init (snoc a x : Fin (n + 2) → α)) from rfl,
    init_snoc, contractNth_apply_of_gt _ _ _ _ (by simp [j.isLt]), succ_last, snoc_last]

open _root_.Fin in
/-- Contracting the last two entries of `Fin.snoc a x`.
(Tau Ceti: `Fin.contractNth_castSucc_last_snoc`) -/
theorem Fin.contractNth_castSucc_last_snoc {α : Sort*} {n : ℕ} (op : α → α → α) (a : Fin (n + 1) → α) (x : α) :
    contractNth (last n).castSucc op (snoc a x) = snoc (init a) (op (a (last n)) x) := by
  rw [← snoc_init_self (contractNth (last n).castSucc op (snoc a x)),
    show init (contractNth (last n).castSucc op (snoc a x)) =
      contractNth (last n) op (init (snoc a x : Fin (n + 2) → α)) from rfl,
    init_snoc, contractNth_last, contractNth_apply_of_eq _ _ _ _ (by simp), succ_last,
    snoc_castSucc, snoc_last]

open _root_.Fin in
/-- A contraction removes the second entry and overwrites the first with the combined value.
(Tau Ceti: `Fin.contractNth_castSucc_eq_update_removeNth_succ`) -/
theorem Fin.contractNth_castSucc_eq_update_removeNth_succ {α : Sort*} {n : ℕ} (op : α → α → α) (j : Fin (n + 1)) (a : Fin (n + 2) → α) :
    contractNth j.castSucc op a =
      Function.update (removeNth j.succ a) j (op (a j.castSucc) (a j.succ)) := by
  have h_of_lt (k : Fin (n + 1)) (hkj : k < j) :
      j.castSucc.contractNth op a k = Function.update (j.succ.removeNth a) j (op (a j.castSucc) (a j.succ)) k := by
    rw [Function.update_of_ne hkj.ne, contractNth_apply_of_lt _ _ _ _ hkj, removeNth_apply,
      succAbove_of_castSucc_lt _ _ (by simpa using hkj.le)]
  have h_self (k : Fin (n + 1)) :
      k.castSucc.contractNth op a k = Function.update (k.succ.removeNth a) k (op (a k.castSucc) (a k.succ)) k := by
    rw [Function.update_self, contractNth_apply_of_eq _ _ _ _ rfl]
  have h_of_gt (k : Fin (n + 1)) (hkj : j < k) :
      j.castSucc.contractNth op a k = Function.update (j.succ.removeNth a) j (op (a j.castSucc) (a j.succ)) k := by
    rw [Function.update_of_ne hkj.ne', contractNth_apply_of_gt _ _ _ _ hkj, removeNth_apply,
      succAbove_of_lt_succ _ _ (by simpa using hkj)]
  show contractNth j.castSucc op a = Function.update (removeNth j.succ a) j (op (a j.castSucc) (a j.succ))
  funext k
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · exact h_of_lt k hkj
  · exact h_self k
  · exact h_of_gt k hkj

open _root_.Fin in
/-- Removing the second of two neighbours and overwriting the first with it is the same as removing the first.
(Tau Ceti: `Fin.update_removeNth_succ_eq_removeNth_castSucc`) -/
theorem Fin.update_removeNth_succ_eq_removeNth_castSucc {α : Sort*} {n : ℕ} (j : Fin (n + 1))
    (a : Fin (n + 2) → α) :
    Function.update (removeNth j.succ a) j (a j.succ) = removeNth j.castSucc a := by
  have h_of_lt (k : Fin (n + 1)) (hkj : k < j) : Function.update (j.succ.removeNth a) j (a j.succ) k = j.castSucc.removeNth a k := by
    rw [Function.update_of_ne hkj.ne, removeNth_apply, removeNth_apply,
      succAbove_of_castSucc_lt _ _ (by simpa using hkj.le),
      succAbove_of_castSucc_lt _ _ (by simpa using hkj)]
  have h_self (k : Fin (n + 1)) : Function.update (k.succ.removeNth a) k (a k.succ) k = k.castSucc.removeNth a k := by
    rw [Function.update_self, removeNth_apply, succAbove_castSucc_self]
  have h_of_gt (k : Fin (n + 1)) (hkj : j < k) : Function.update (j.succ.removeNth a) j (a j.succ) k = j.castSucc.removeNth a k := by
    rw [Function.update_of_ne hkj.ne', removeNth_apply, removeNth_apply,
      succAbove_of_lt_succ _ _ (by simpa using hkj),
      succAbove_of_le_castSucc _ _ (by simpa using hkj.le)]
  show Function.update (removeNth j.succ a) j (a j.succ) = removeNth j.castSucc a
  funext k
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · exact h_of_lt k hkj
  · exact h_self k
  · exact h_of_gt k hkj

open _root_.Fin in
/-- Removing an entry of `Fin.cons x a` after the first removes it from `a`.
(Tau Ceti: `Fin.removeNth_succ_cons`) -/
theorem Fin.removeNth_succ_cons {α : Sort*} {n : ℕ} (j : Fin (n + 1)) (x : α) (a : Fin (n + 1) → α) :
    removeNth j.succ (cons x a : Fin (n + 2) → α) = cons x (removeNth j a) := by
  funext k
  cases k using Fin.cases <;> simp [removeNth_apply]

end Paclib
