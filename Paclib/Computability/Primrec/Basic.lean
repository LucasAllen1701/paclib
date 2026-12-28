/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Computability.Primrec.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Primrec in
/-- A function `f` on the integers is primitive recursive if `n ↦ f n` and `n ↦ f (-(n + 1))` are
primitive recursive on the natural numbers. (abc-lean: `Primrec.of_natCast_of_negSucc`) -/
theorem Primrec.of_natCast_of_negSucc {α : Type*} [Primcodable α] {f : ℤ → α}
    (nonneg : Primrec fun n : ℕ => f n) (neg : Primrec fun n => f (Int.negSucc n)) :
    Primrec f := by
  have split : Primrec Equiv.intEquivNatSumNat :=
    encode_iff.1 (Primrec.encode.of_eq fun a => by cases a <;> rfl)
  have by_summand := sumCasesOn split (nonneg.comp snd).to₂ (neg.comp snd).to₂
  show Primrec f
  exact by_summand.of_eq fun a => by cases a <;> rfl

open _root_.Primrec in
/-- (abc-lean: `Primrec.int_toNat`) -/
theorem Primrec.int_toNat :
    Primrec Int.toNat := of_natCast_of_negSucc .id (const 0)

open _root_.Primrec in
/-- (abc-lean: `Primrec.int_natAbs`) -/
theorem Primrec.int_natAbs :
    Primrec Int.natAbs := of_natCast_of_negSucc .id succ

open _root_.Primrec in
/-- An integer function is primitive recursive if it is the difference of two primitive recursive
functions `p` and `n` with natural values. (abc-lean: `Primrec.of_eq_sub`) -/
theorem Primrec.of_eq_sub {α : Type*} [Primcodable α] {f : α → ℤ} (p n : α → ℕ)
    (eq : ∀ a, f a = p a - n a) (hp : Primrec p) (hn : Primrec n) :
    Primrec f := by
  have by_order : Primrec fun a =>
      if n a ≤ p a then ((p a - n a : ℕ) : ℤ) else .negSucc (n a - (p a + 1)) :=
    ite (nat_le.comp hn hp) (encode_iff.mp (nat_double.comp (nat_sub.comp hp hn)))
      (encode_iff.mp (nat_double_succ.comp (nat_sub.comp hn (succ.comp hp))))
  show Primrec f
  exact by_order.of_eq fun a => by grind

open _root_.Primrec in
/-- (abc-lean: `Primrec.int_neg`) -/
theorem Primrec.int_neg :
    Primrec fun a : ℤ => -a :=
  of_eq_sub Int.natAbs (2 * ·.toNat) (by omega) int_natAbs (nat_mul.comp (const 2) int_toNat)

open _root_.Primrec in
/-- Addition of integers is primitive recursive: in terms of positive and negative parts, `a + b =
(a⁺ + b⁺) - (a⁻ + b⁻)`. (abc-lean: `Primrec.int_add`) -/
theorem Primrec.int_add :
    Primrec fun p : ℤ × ℤ => p.1 + p.2 :=
  of_eq_sub (fun p => p.1.toNat + p.2.toNat) (fun p => (-p.1).toNat + (-p.2).toNat) (by grind)
    (nat_add.comp (int_toNat.comp fst) (int_toNat.comp snd))
    (nat_add.comp (int_toNat.comp (int_neg.comp fst)) (int_toNat.comp (int_neg.comp snd)))

open _root_.Primrec in
/-- Multiplication of integers is primitive recursive: in terms of positive and negative parts, `a
b = (a⁺ b⁺ + a⁻ b⁻) - (a⁺ b⁻ + a⁻ b⁺)`. (abc-lean: `Primrec.int_mul`) -/
theorem Primrec.int_mul :
    Primrec fun p : ℤ × ℤ => p.1 * p.2 := by
  have h_fst := int_toNat.comp (fst (α := ℤ) (β := ℤ))
  have h_snd := int_toNat.comp (snd (α := ℤ) (β := ℤ))
  have h_neg_fst := int_toNat.comp (int_neg.comp (fst (α := ℤ) (β := ℤ)))
  have h_neg_snd := int_toNat.comp (int_neg.comp (snd (α := ℤ) (β := ℤ)))
  show Primrec fun p : ℤ × ℤ => p.1 * p.2
  refine of_eq_sub (fun p => p.1.toNat * p.2.toNat + (-p.1).toNat * (-p.2).toNat)
    (fun p => p.1.toNat * (-p.2).toNat + (-p.1).toNat * p.2.toNat) (fun (a, b) => ?_)
    (nat_add.comp (nat_mul.comp h_fst h_snd) (nat_mul.comp h_neg_fst h_neg_snd))
    (nat_add.comp (nat_mul.comp h_fst h_neg_snd) (nat_mul.comp h_neg_fst h_snd))
  dsimp only
  conv_lhs => rw [← a.toNat_sub_toNat_neg, ← b.toNat_sub_toNat_neg]
  push_cast
  ring

open _root_.Primrec in
/-- The condition `0 ≤ a` on an integer is primitive recursive. (abc-lean: `Primrec.int_nonneg`)
-/
theorem Primrec.int_nonneg :
    PrimrecPred fun a : ℤ => 0 ≤ a :=
  (Primrec.eq.comp (int_toNat.comp int_neg) (const 0)).of_eq (by simp)

open _root_.Primrec in
/-- (abc-lean: `Primrec.nat_factorial`) -/
theorem Primrec.nat_factorial :
    Primrec Nat.factorial := by
  have step : Primrec₂ fun n p : ℕ => (n + 1) * p := nat_mul.comp (succ.comp fst) snd
  show Primrec Nat.factorial
  exact (nat_rec₁ 1 step).of_eq fun n => by induction n <;> simp [*, Nat.factorial]

end Paclib
