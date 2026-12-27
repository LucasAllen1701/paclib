/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.RingTheory.Polynomial.Chebyshev`.
-/

namespace Paclib

open _root_.Polynomial Finset
variable {R : Type*}
variable [CommRing R] [IsDomain R]

/-- (crypto-notes: `Polynomial.Chebyshev.natDegree_T_le`) -/
theorem Polynomial.Chebyshev.natDegree_T_natCast_le (R : Type*) [CommRing R] (n : ℕ) : (Chebyshev.T R n).natDegree ≤ n :=
  Chebyshev.map_T (Int.castRingHom R) n ▸ natDegree_map_le.trans (Chebyshev.natDegree_T ℤ n).le

end Paclib
