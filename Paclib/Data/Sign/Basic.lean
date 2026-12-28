/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/lsernau/abc-lean (commit 6b1a33c), Apache 2.0:
Copyright 2026 Anthropic, PBC.
-/
import Mathlib.Data.Sign.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Sign.Basic`

## From abc-lean

The lemmas marked "abc-lean" are adapted from abc-lean, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Rat _root_.Asymptotics _root_.Filter _root_.Set _root_.SignType in
open scoped _root_.Polynomial in
/-- A rational number keeps its sign when it is read as a real number. (abc-lean: `Rat.sign_cast`)
-/
theorem Rat.sign_cast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (q : ℚ) :
    sign (q : K) = sign q := by simp [sign_apply]

open _root_.Asymptotics _root_.SignType in
/-- Asymptotically equivalent functions eventually have the same sign. (abc-lean:
`Asymptotics.IsEquivalent.eventually_sign_eq`) -/
theorem Asymptotics.IsEquivalent.eventually_sign_eq {ι K : Type*} [NormedField K] [LinearOrder K]
    [IsStrictOrderedRing K] [OrderTopology K] {l : Filter ι} {u v : ι → K} (near : u ~[l] v) :
    ∀ᶠ i in l, sign (u i) = sign (v i) := by
  have h_eventually_sign_eq_sign (φ : ι → K) (φ_pos : ∀ᶠ (x : ι) in l, 0 < φ x) (eq : u =ᶠ[l] φ * v) : ∀ᶠ i in l, sign (u i) = sign (v i) := by
    filter_upwards [φ_pos, eq] with i φ_pos eq
    simp [eq, sign_mul, φ_pos]
  show ∀ᶠ i in l, sign (u i) = sign (v i)
  obtain ⟨φ, φ_pos, eq⟩ := near.exists_pos_eq_mul
  exact h_eventually_sign_eq_sign φ φ_pos eq

open _root_.Filter _root_.SignType _root_.Polynomial in
/-- For large positive `t`, a polynomial has at `t` the sign of its leading coefficient.
(abc-lean: `Polynomial.eventually_sign_eval_atTop`) -/
theorem Polynomial.eventually_sign_eval_atTop {K : Type*} [NormedField K] [LinearOrder K]
    [IsStrictOrderedRing K] [OrderTopology K] (r : K[X]) :
    ∀ᶠ t in atTop, sign (r.eval t) = sign r.leadingCoeff := by
  filter_upwards [Paclib.Asymptotics.IsEquivalent.eventually_sign_eq r.isEquivalent_atTop_lead, eventually_gt_atTop 0]
    with t same pos
  simp [same, sign_mul, pos]

end Paclib
