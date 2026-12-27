/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd), which is dual licensed, MIT or CC0.
-/
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Basic lemmas from the crypto-notes library

Lemmas that at least two other files of the library use, whose statements mention only Lean and Mathlib, and which `exact?`
does not prove (`docs/crypto-notes.md`). They are at the place of `Mathlib.Analysis.Calculus.MeanValue`.
-/

namespace Paclib

/-- A bound on the derivative is a Lipschitz constant. (crypto-notes: `abs_sub_le_mul_of_hasDerivAt`) -/
theorem abs_sub_le_mul_of_hasDerivAt {f f' : ℝ → ℝ} {x y C : ℝ} {s : Set ℝ} [hs : s.OrdConnected]
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ s, |f' x| ≤ C) (hx : x ∈ s) (hy : y ∈ s) : |f y - f x| ≤ C * |y - x| :=
  hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hf z hz).hasDerivWithinAt) h hx hy

end Paclib
