/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The lemmas generalize statements in https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic

/-!
# Basic lemmas from the VP ≠ VNP and ETH projects

General forms of statements that repeat in the proofs of VP ≠ VNP and the refutations of ETH by Anthropic and OpenAI, that mention
only Lean and Mathlib, and that `exact?` does not prove (`docs/A5-library.md`).
They are at the place of `Mathlib.RingTheory.Jacobson.Ring`.
-/

namespace Paclib

/-- (A5: found 2 times in Anthropic VP ≠ VNP) -/
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  have h_isMaximal_span : ∀ p : ℕ, p.Prime → (Ideal.span {(p : ℤ)}).IsMaximal := fun p hp =>
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  have h_natCast_dvd : ∀ x ∈ (⊥ : Ideal ℤ).jacobson, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x := fun x hx p hp =>
    Ideal.mem_span_singleton.1 (Ideal.mem_sInf.1 hx ⟨bot_le, h_isMaximal_span p hp⟩)
  have h_eq_zero_of_mem_jacobson_bot : ∀ x ∈ (⊥ : Ideal ℤ).jacobson, x = 0 := fun x hx =>
    (Nat.exists_infinite_primes (x.natAbs + 1)).elim fun p hp => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h_natCast_dvd x hx p hp.2) hp.1
  have h_jacobson_eq (P : Ideal ℤ) [hP : P.IsPrime] (hP0 : P ≠ ⊥) : P.jacobson = P :=
    Ideal.jacobson_eq_self_of_isMaximal (H := hP.isMaximal hP0)
  have h_jacobson_of_isPrime : ∀ P : Ideal ℤ, P.IsPrime → P.jacobson = P := fun P hP => by
    rcases eq_or_ne P ⊥ with rfl | hP0
    · exact le_antisymm h_eq_zero_of_mem_jacobson_bot Ideal.le_jacobson
    · exact h_jacobson_eq P hP0
  show IsJacobsonRing ℤ
  exact isJacobsonRing_iff_prime_eq.2 h_jacobson_of_isPrime

end Paclib
