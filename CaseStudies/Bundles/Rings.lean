/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Paclib.Algebra.Ring.CompTypeclasses

/-!
# The rings with homomorphisms in Mathlib are systems of rings

Links from the bundles of `RingHomInvPair` and `RingHomCompTriple` in docs/bundles.md to `RingSystem` (docs/ring-systems.md). Each theorem says that the hypotheses
hold exactly when the homomorphisms are the maps of a system. The preorder on the indices is what tells the bundles apart:

| Bundle | Preorder | Theorem |
|---|---|---|
| `RingHomInvPair σ₁₂ σ₂₁` | `1 ~ 2` | `ringHomInvPair_iff` |
| `RingHomCompTriple σ₁₂ σ₂₃ σ₁₃` | `1 ≤ 2 ≤ 3` | `ringHomCompTriple_iff` |
| row 3 of the table, 8 hypotheses | `1 ~ 2 ~ 3` | `row3_iff` |
| row 8 of the table, 8 hypotheses | `1 ~ 2 ≤ 3 ~ 4` | `row8_iff` |
| row 17 of the table, 4 hypotheses | `3 ≤ 1 ~ 2` | `row17_iff` |

Here `i ~ j` means `i ≤ j` and `j ≤ i`. The rings are in one universe, because `R` is one function. Mathlib lets each ring have its own.
-/

namespace Paclib.Rings

universe u

/-- The indices. A bundle with fewer rings uses the first two or three. -/
inductive Two | one | two
@[inherit_doc Two] inductive Three | one | two | three
@[inherit_doc Two] inductive Four | one | two | three | four

/-- The rings as a family. -/
abbrev two (R₁ R₂ : Type u) : Two → Type u | .one => R₁ | .two => R₂
@[inherit_doc two] abbrev three (R₁ R₂ R₃ : Type u) : Three → Type u | .one => R₁ | .two => R₂ | .three => R₃
@[inherit_doc two] abbrev four (R₁ R₂ R₃ R₄ : Type u) : Four → Type u | .one => R₁ | .two => R₂ | .three => R₃ | .four => R₄

variable {R₁ R₂ R₃ R₄ : Type u} [i₁ : Semiring R₁] [i₂ : Semiring R₂] [i₃ : Semiring R₃] [i₄ : Semiring R₄]

instance twoSemiring : ∀ i, Semiring (two R₁ R₂ i) | .one => i₁ | .two => i₂
instance threeSemiring : ∀ i, Semiring (three R₁ R₂ R₃ i) | .one => i₁ | .two => i₂ | .three => i₃
instance fourSemiring : ∀ i, Semiring (four R₁ R₂ R₃ R₄ i) | .one => i₁ | .two => i₂ | .three => i₃ | .four => i₄

variable {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} {σ₂₃ : R₂ →+* R₃} {σ₃₂ : R₃ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₃₁ : R₃ →+* R₁}
  {σ₃₄ : R₃ →+* R₄} {σ₄₃ : R₄ →+* R₃} {σ₂₄ : R₂ →+* R₄} {σ₁₄ : R₁ →+* R₄}

/-! ## A pair of inverse homomorphisms -/

/-- The preorder `1 ~ 2`. -/
abbrev ringHomInvPairOrder : Preorder Two := Preorder.lift (fun | .one => 0 | .two => 0 : Two → ℕ)

theorem ringHomInvPair_iff :
    RingHomInvPair σ₁₂ σ₂₁ ↔
      let := ringHomInvPairOrder
      ∃ S : RingSystem (two R₁ R₂),
        S.map (i := .one) (j := .two) (by decide) = σ₁₂ ∧ S.map (i := .two) (j := .one) (by decide) = σ₂₁ := by
  let := ringHomInvPairOrder
  constructor
  · intro h1
    let map : ∀ i j : Two, i ≤ j → two R₁ R₂ i →+* two R₁ R₂ j
      | .one, .one, _ => RingHom.id R₁ | .one, .two, _ => σ₁₂
      | .two, .one, _ => σ₂₁ | .two, .two, _ => RingHom.id R₂
    have hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), (map j k hjk).comp (map i j hij) = map i k (hij.trans hjk) := by
      intro i j k hij hjk
      cases i <;> cases j <;> cases k <;>
        first
        | exact RingHom.id_comp _ | exact h1.comp_eq | exact h1.comp_eq₂
    exact ⟨⟨map, fun i ↦ by cases i <;> rfl, hcomp⟩, rfl, rfl⟩
  · rintro ⟨S, rfl, rfl⟩
    exact S.ringHomInvPair _ _

/-! ## One composition -/

/-- The preorder `1 ≤ 2 ≤ 3`. -/
abbrev ringHomCompTripleOrder : Preorder Three := Preorder.lift (fun | .one => 0 | .two => 1 | .three => 2 : Three → ℕ)

/-- For rings that are a family already. `R` may be a family of fields, or of any other rings. -/
theorem ringHomCompTriple_iff_family {R : Three → Type*} [∀ i, Semiring (R i)]
    {σ₁₂ : R .one →+* R .two} {σ₂₃ : R .two →+* R .three} {σ₁₃ : R .one →+* R .three} :
    RingHomCompTriple σ₁₂ σ₂₃ σ₁₃ ↔
      let := ringHomCompTripleOrder
      ∃ S : RingSystem R,
        S.map (i := .one) (j := .two) (by decide) = σ₁₂ ∧ S.map (i := .one) (j := .three) (by decide) = σ₁₃ ∧
        S.map (i := .two) (j := .three) (by decide) = σ₂₃ := by
  let := ringHomCompTripleOrder
  constructor
  · intro h1
    let map : ∀ i j : Three, i ≤ j → R i →+* R j
      | .one, .one, _ => RingHom.id (R .one) | .one, .two, _ => σ₁₂ | .one, .three, _ => σ₁₃
      | .two, .one, h => absurd h (by decide) | .two, .two, _ => RingHom.id (R .two) | .two, .three, _ => σ₂₃
      | .three, .one, h => absurd h (by decide) | .three, .two, h => absurd h (by decide) | .three, .three, _ => RingHom.id (R .three)
    have hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), (map j k hjk).comp (map i j hij) = map i k (hij.trans hjk) := by
      intro i j k hij hjk
      cases i <;> cases j <;> cases k <;>
        first
        | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact RingHom.id_comp _
        | exact h1.comp_eq
    exact ⟨⟨map, fun i ↦ by cases i <;> rfl, hcomp⟩, rfl, rfl, rfl⟩
  · rintro ⟨S, rfl, rfl, rfl⟩
    exact S.ringHomCompTriple _ _ _

/-- For three rings. -/
theorem ringHomCompTriple_iff :
    RingHomCompTriple σ₁₂ σ₂₃ σ₁₃ ↔
      let := ringHomCompTripleOrder
      ∃ S : RingSystem (three R₁ R₂ R₃),
        S.map (i := .one) (j := .two) (by decide) = σ₁₂ ∧ S.map (i := .one) (j := .three) (by decide) = σ₁₃ ∧
        S.map (i := .two) (j := .three) (by decide) = σ₂₃ :=
  ringHomCompTriple_iff_family (R := three R₁ R₂ R₃)

/-! ## Three rings with maps both ways -/

/-- The preorder `1 ~ 2 ~ 3`. -/
abbrev row3Order : Preorder Three := Preorder.lift (fun | .one => 0 | .two => 0 | .three => 0 : Three → ℕ)

theorem row3_iff :
    (RingHomInvPair σ₁₂ σ₂₁ ∧ RingHomInvPair σ₂₁ σ₁₂ ∧ RingHomInvPair σ₂₃ σ₃₂ ∧ RingHomInvPair σ₃₂ σ₂₃ ∧
      RingHomInvPair σ₁₃ σ₃₁ ∧ RingHomInvPair σ₃₁ σ₁₃ ∧ RingHomCompTriple σ₁₂ σ₂₃ σ₁₃ ∧ RingHomCompTriple σ₃₂ σ₂₁ σ₃₁) ↔
      let := row3Order
      ∃ S : RingSystem (three R₁ R₂ R₃),
        S.map (i := .one) (j := .two) (by decide) = σ₁₂ ∧ S.map (i := .one) (j := .three) (by decide) = σ₁₃ ∧
        S.map (i := .two) (j := .one) (by decide) = σ₂₁ ∧ S.map (i := .two) (j := .three) (by decide) = σ₂₃ ∧
        S.map (i := .three) (j := .one) (by decide) = σ₃₁ ∧ S.map (i := .three) (j := .two) (by decide) = σ₃₂ := by
  let := row3Order
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    let map : ∀ i j : Three, i ≤ j → three R₁ R₂ R₃ i →+* three R₁ R₂ R₃ j
      | .one, .one, _ => RingHom.id R₁ | .one, .two, _ => σ₁₂ | .one, .three, _ => σ₁₃
      | .two, .one, _ => σ₂₁ | .two, .two, _ => RingHom.id R₂ | .two, .three, _ => σ₂₃
      | .three, .one, _ => σ₃₁ | .three, .two, _ => σ₃₂ | .three, .three, _ => RingHom.id R₃
    have e₁₂₁ := RingHom.congr_fun h1.comp_eq
    have e₁₂₃ := RingHom.congr_fun h7.comp_eq
    have e₁₃₁ := RingHom.congr_fun h5.comp_eq
    have e₂₁₂ := RingHom.congr_fun h1.comp_eq₂
    have e₂₃₂ := RingHom.congr_fun h3.comp_eq
    have e₃₁₃ := RingHom.congr_fun h5.comp_eq₂
    have e₃₂₁ := RingHom.congr_fun h8.comp_eq
    have e₃₂₃ := RingHom.congr_fun h3.comp_eq₂
    simp only [RingHom.comp_apply, RingHom.id_apply] at e₁₂₁ e₁₂₃ e₁₃₁ e₂₁₂ e₂₃₂ e₃₁₃ e₃₂₁ e₃₂₃
    have h₁₃₂ : σ₃₂.comp σ₁₃ = σ₁₂ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have h₂₁₃ : σ₁₃.comp σ₂₁ = σ₂₃ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have h₂₃₁ : σ₃₁.comp σ₂₃ = σ₂₁ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have h₃₁₂ : σ₁₂.comp σ₃₁ = σ₃₂ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), (map j k hjk).comp (map i j hij) = map i k (hij.trans hjk) := by
      intro i j k hij hjk
      cases i <;> cases j <;> cases k <;>
        first
        | exact RingHom.id_comp _ | exact h1.comp_eq | exact h7.comp_eq
        | exact h5.comp_eq | exact h₁₃₂ | exact h1.comp_eq₂ | exact h₂₁₃
        | exact h₂₃₁ | exact h3.comp_eq | exact h₃₁₂ | exact h5.comp_eq₂
        | exact h8.comp_eq | exact h3.comp_eq₂
    exact ⟨⟨map, fun i ↦ by cases i <;> rfl, hcomp⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨S, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨S.ringHomInvPair _ _, S.ringHomInvPair _ _, S.ringHomInvPair _ _, S.ringHomInvPair _ _,
      S.ringHomInvPair _ _, S.ringHomInvPair _ _, S.ringHomCompTriple _ _ _, S.ringHomCompTriple _ _ _⟩

/-! ## Two isomorphic rings with maps to two isomorphic rings -/

/-- The preorder `1 ~ 2 ≤ 3 ~ 4`. -/
abbrev row8Order : Preorder Four := Preorder.lift (fun | .one => 0 | .two => 0 | .three => 1 | .four => 1 : Four → ℕ)

theorem row8_iff :
    (RingHomInvPair σ₁₂ σ₂₁ ∧ RingHomInvPair σ₂₁ σ₁₂ ∧ RingHomCompTriple σ₁₂ σ₂₃ σ₁₃ ∧ RingHomInvPair σ₃₄ σ₄₃ ∧
      RingHomInvPair σ₄₃ σ₃₄ ∧ RingHomCompTriple σ₂₁ σ₁₄ σ₂₄ ∧ RingHomCompTriple σ₂₄ σ₄₃ σ₂₃ ∧ RingHomCompTriple σ₁₃ σ₃₄ σ₁₄) ↔
      let := row8Order
      ∃ S : RingSystem (four R₁ R₂ R₃ R₄),
        S.map (i := .one) (j := .two) (by decide) = σ₁₂ ∧ S.map (i := .one) (j := .three) (by decide) = σ₁₃ ∧
        S.map (i := .one) (j := .four) (by decide) = σ₁₄ ∧ S.map (i := .two) (j := .one) (by decide) = σ₂₁ ∧
        S.map (i := .two) (j := .three) (by decide) = σ₂₃ ∧ S.map (i := .two) (j := .four) (by decide) = σ₂₄ ∧
        S.map (i := .three) (j := .four) (by decide) = σ₃₄ ∧ S.map (i := .four) (j := .three) (by decide) = σ₄₃ := by
  let := row8Order
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    let map : ∀ i j : Four, i ≤ j → four R₁ R₂ R₃ R₄ i →+* four R₁ R₂ R₃ R₄ j
      | .one, .one, _ => RingHom.id R₁ | .one, .two, _ => σ₁₂ | .one, .three, _ => σ₁₃ | .one, .four, _ => σ₁₄
      | .two, .one, _ => σ₂₁ | .two, .two, _ => RingHom.id R₂ | .two, .three, _ => σ₂₃ | .two, .four, _ => σ₂₄
      | .three, .one, h => absurd h (by decide) | .three, .two, h => absurd h (by decide)
      | .three, .three, _ => RingHom.id R₃ | .three, .four, _ => σ₃₄
      | .four, .one, h => absurd h (by decide) | .four, .two, h => absurd h (by decide)
      | .four, .three, _ => σ₄₃ | .four, .four, _ => RingHom.id R₄
    have e₁₂₁ := RingHom.congr_fun h1.comp_eq
    have e₁₂₃ := RingHom.congr_fun h3.comp_eq
    have e₁₃₄ := RingHom.congr_fun h8.comp_eq
    have e₂₁₂ := RingHom.congr_fun h1.comp_eq₂
    have e₂₁₄ := RingHom.congr_fun h6.comp_eq
    have e₂₄₃ := RingHom.congr_fun h7.comp_eq
    have e₃₄₃ := RingHom.congr_fun h4.comp_eq
    have e₄₃₄ := RingHom.congr_fun h4.comp_eq₂
    simp only [RingHom.comp_apply, RingHom.id_apply] at e₁₂₁ e₁₂₃ e₁₃₄ e₂₁₂ e₂₁₄ e₂₄₃ e₃₄₃ e₄₃₄
    have h₁₂₄ : σ₂₄.comp σ₁₂ = σ₁₄ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have h₁₄₃ : σ₄₃.comp σ₁₄ = σ₁₃ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have h₂₁₃ : σ₁₃.comp σ₂₁ = σ₂₃ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have h₂₃₄ : σ₃₄.comp σ₂₃ = σ₂₄ := RingHom.ext fun x ↦ by grind [RingHom.comp_apply]
    have hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), (map j k hjk).comp (map i j hij) = map i k (hij.trans hjk) := by
      intro i j k hij hjk
      cases i <;> cases j <;> cases k <;>
        first
        | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact RingHom.id_comp _
        | exact h1.comp_eq | exact h3.comp_eq | exact h₁₂₄ | exact h8.comp_eq
        | exact h₁₄₃ | exact h1.comp_eq₂ | exact h₂₁₃ | exact h6.comp_eq
        | exact h₂₃₄ | exact h7.comp_eq | exact h4.comp_eq | exact h4.comp_eq₂
    exact ⟨⟨map, fun i ↦ by cases i <;> rfl, hcomp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨S, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨S.ringHomInvPair _ _, S.ringHomInvPair _ _, S.ringHomCompTriple _ _ _, S.ringHomInvPair _ _,
      S.ringHomInvPair _ _, S.ringHomCompTriple _ _ _, S.ringHomCompTriple _ _ _, S.ringHomCompTriple _ _ _⟩

/-! ## One ring with maps to two isomorphic rings -/

/-- The preorder `3 ≤ 1 ~ 2`. -/
abbrev row17Order : Preorder Three := Preorder.lift (fun | .one => 1 | .two => 1 | .three => 0 : Three → ℕ)

theorem row17_iff :
    (RingHomInvPair σ₁₂ σ₂₁ ∧ RingHomInvPair σ₂₁ σ₁₂ ∧ RingHomCompTriple σ₃₂ σ₂₁ σ₃₁ ∧ RingHomCompTriple σ₃₁ σ₁₂ σ₃₂) ↔
      let := row17Order
      ∃ S : RingSystem (three R₁ R₂ R₃),
        S.map (i := .one) (j := .two) (by decide) = σ₁₂ ∧ S.map (i := .two) (j := .one) (by decide) = σ₂₁ ∧
        S.map (i := .three) (j := .one) (by decide) = σ₃₁ ∧ S.map (i := .three) (j := .two) (by decide) = σ₃₂ := by
  let := row17Order
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    let map : ∀ i j : Three, i ≤ j → three R₁ R₂ R₃ i →+* three R₁ R₂ R₃ j
      | .one, .one, _ => RingHom.id R₁ | .one, .two, _ => σ₁₂ | .one, .three, h => absurd h (by decide)
      | .two, .one, _ => σ₂₁ | .two, .two, _ => RingHom.id R₂ | .two, .three, h => absurd h (by decide)
      | .three, .one, _ => σ₃₁ | .three, .two, _ => σ₃₂ | .three, .three, _ => RingHom.id R₃
    have hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), (map j k hjk).comp (map i j hij) = map i k (hij.trans hjk) := by
      intro i j k hij hjk
      cases i <;> cases j <;> cases k <;>
        first
        | exact absurd hij (by decide) | exact absurd hjk (by decide) | exact RingHom.id_comp _
        | exact h1.comp_eq | exact h1.comp_eq₂ | exact h4.comp_eq | exact h3.comp_eq
    exact ⟨⟨map, fun i ↦ by cases i <;> rfl, hcomp⟩, rfl, rfl, rfl, rfl⟩
  · rintro ⟨S, rfl, rfl, rfl, rfl⟩
    exact ⟨S.ringHomInvPair _ _, S.ringHomInvPair _ _, S.ringHomCompTriple _ _ _, S.ringHomCompTriple _ _ _⟩

end Paclib.Rings
