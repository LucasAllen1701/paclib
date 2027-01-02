/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import CaseStudies.Bundles.Rings
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Theorems of Mathlib about three rings, for a system of rings

Mathlib states its theorems about semilinear maps for three rings `R₁`, `R₂`, `R₃`, with a hypothesis for each pair and triple of
homomorphisms. Here five of them are stated for a `RingSystem` with any number of rings (`General`), and the originals are proved from
those (`Originals`). docs/ring-systems.md §7 says what this shows.

The system says that the homomorphisms fit together, so the hypotheses `RingHomCompTriple` and `RingHomInvPair` go. What is left is what
the proof uses, such as `RingHomSurjective`.

| Theorem of Mathlib | Hypotheses on the homomorphisms | For a system |
|---|---|---|
| `LinearMap.ker_comp_of_ker_eq_bot` | 1 | `i ≤ j ≤ k` |
| `LinearMap.range_comp` | 4 | `i ≤ j ≤ k`, two of the maps surjective |
| `ContinuousLinearMap.opNorm_comp_le` | 3 | `i ≤ j ≤ k`, two of the maps isometric |
| `LinearEquiv.toLinearMap_symm_comp_eq` | 4 | `k ≤ i ~ j` |
| `LinearEquiv.trans_symm` | 8 | every pair has a map |
-/

namespace Paclib.Rings

universe u

/-! ## The general theorems -/

section General

variable {I : Type*} [Preorder I] {R : I → Type*} [∀ i, Semiring (R i)] {S : RingSystem R} {i j k : I} {hij : i ≤ j} {hjk : j ≤ k}
  {hki : k ≤ i} {hkj : k ≤ j} {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module (R i) M₁] [Module (R j) M₂] [Module (R k) M₃]

theorem ker_comp_of_ker_eq_bot (f : M₁ →ₛₗ[S.map hij] M₂) {g : M₂ →ₛₗ[S.map hjk] M₃} (hg : LinearMap.ker g = ⊥) :
    LinearMap.ker (g.comp f) = LinearMap.ker f := by
  rw [LinearMap.ker_comp, hg, Submodule.comap_bot]

/-- Mathlib also assumes that the third homomorphism is surjective. Here that follows, and the statement says so. -/
theorem range_comp [RingHomSurjective (S.map hij)] [RingHomSurjective (S.map hjk)] (f : M₁ →ₛₗ[S.map hij] M₂) (g : M₂ →ₛₗ[S.map hjk] M₃) :
    have : RingHomSurjective (S.map (hij.trans hjk)) := .comp (σ₁₂ := S.map hij) (σ₂₃ := S.map hjk)
    LinearMap.range (g.comp f) = (LinearMap.range f).map g :=
  SetLike.coe_injective (Set.range_comp g f)

theorem toLinearMap_symm_comp_eq [Fact (i ≤ j)] [Fact (j ≤ i)] (e : M₁ ≃ₛₗ[S.map hij] M₂) (f : M₃ →ₛₗ[S.map hki] M₁)
    (g : M₃ →ₛₗ[S.map hkj] M₂) :
    e.symm.toLinearMap.comp g = f ↔ g = e.toLinearMap.comp f := by
  have h_symm_comp : e.symm.toLinearMap.comp (e.toLinearMap.comp f) = f := by ext; simp
  have h_comp_symm : e.toLinearMap.comp (e.symm.toLinearMap.comp g) = g := by ext; simp
  show e.symm.toLinearMap.comp g = f ↔ g = e.toLinearMap.comp f
  exact ⟨fun h ↦ h ▸ h_comp_symm.symm, fun h ↦ h ▸ h_symm_comp⟩

theorem trans_symm [∀ i j : I, Fact (i ≤ j)] (e : M₁ ≃ₛₗ[S.map hij] M₂) (e' : M₂ ≃ₛₗ[S.map hjk] M₃) :
    (e.trans e').symm = e'.symm.trans e.symm :=
  rfl

variable {K : I → Type*} [∀ i, NontriviallyNormedField (K i)] {T : RingSystem K} {E F G : Type*} [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] [NormedSpace (K i) E] [NormedSpace (K j) F] [NormedSpace (K k) G]

theorem opNorm_comp_le [RingHomIsometric (T.map hij)] [RingHomIsometric (T.map hjk)] (f : E →SL[T.map hij] F) (g : F →SL[T.map hjk] G) :
    ‖g.comp f‖ ≤ ‖g‖ * ‖f‖ := by
  have h_norm_le (x : E) : ‖g.comp f x‖ ≤ ‖g‖ * ‖f‖ * ‖x‖ := by rw [mul_assoc]; exact g.le_opNorm_of_le (f.le_opNorm x)
  show ‖g.comp f‖ ≤ ‖g‖ * ‖f‖
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) h_norm_le

end General

/-! ## The originals

Each proof has two steps. `obtain` says that the three rings form a system, with a theorem of `CaseStudies/Bundles/Rings.lean` for that list of
hypotheses, and the general theorem does the rest. The three rings have to be in one universe, which Mathlib does not ask. -/

section Originals

variable {R₁ R₂ R₃ : Type u} [Semiring R₁] [Semiring R₂] [Semiring R₃] {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁} {σ₂₃ : R₂ →+* R₃}
  {σ₃₂ : R₃ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₃₁ : R₃ →+* R₁} {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module R₁ M₁] [Module R₂ M₂] [Module R₃ M₃]

section

attribute [local instance] ringHomCompTripleOrder

/-- `LinearMap.ker_comp_of_ker_eq_bot` -/
example [h : RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] (f : M₁ →ₛₗ[σ₁₂] M₂) {g : M₂ →ₛₗ[σ₂₃] M₃} (hg : LinearMap.ker g = ⊥) :
    LinearMap.ker (g.comp f : M₁ →ₛₗ[σ₁₃] M₃) = LinearMap.ker f := by
  obtain ⟨S, rfl, rfl, rfl⟩ := ringHomCompTriple_iff.1 h
  exact ker_comp_of_ker_eq_bot f hg

/-- `LinearMap.range_comp` -/
example [h : RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomSurjective σ₁₂] [RingHomSurjective σ₂₃] [RingHomSurjective σ₁₃]
    (f : M₁ →ₛₗ[σ₁₂] M₂) (g : M₂ →ₛₗ[σ₂₃] M₃) :
    LinearMap.range (g.comp f : M₁ →ₛₗ[σ₁₃] M₃) = (LinearMap.range f).map g := by
  obtain ⟨S, rfl, rfl, rfl⟩ := ringHomCompTriple_iff.1 h
  exact range_comp f g

end

section

attribute [local instance] row17Order

local instance : Fact (Three.one ≤ .two) := ⟨by decide⟩
local instance : Fact (Three.two ≤ .one) := ⟨by decide⟩

/-- `LinearEquiv.toLinearMap_symm_comp_eq` -/
example [h1 : RingHomInvPair σ₁₂ σ₂₁] [h2 : RingHomInvPair σ₂₁ σ₁₂] [h3 : RingHomCompTriple σ₃₂ σ₂₁ σ₃₁] [h4 : RingHomCompTriple σ₃₁ σ₁₂ σ₃₂]
    (e : M₁ ≃ₛₗ[σ₁₂] M₂) (f : M₃ →ₛₗ[σ₃₁] M₁) (g : M₃ →ₛₗ[σ₃₂] M₂) :
    e.symm.toLinearMap.comp g = f ↔ g = e.toLinearMap.comp f := by
  obtain ⟨S, rfl, rfl, rfl, rfl⟩ := row17_iff.1 ⟨h1, h2, h3, h4⟩
  exact toLinearMap_symm_comp_eq e f g

end

section

attribute [local instance] row3Order

local instance (i j : Three) : Fact (i ≤ j) := ⟨by cases i <;> cases j <;> decide⟩

/-- `LinearEquiv.trans_symm` -/
example [h1 : RingHomInvPair σ₁₂ σ₂₁] [h2 : RingHomInvPair σ₂₁ σ₁₂] [h3 : RingHomInvPair σ₂₃ σ₃₂] [h4 : RingHomInvPair σ₃₂ σ₂₃]
    [h5 : RingHomInvPair σ₁₃ σ₃₁] [h6 : RingHomInvPair σ₃₁ σ₁₃] [h7 : RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [h8 : RingHomCompTriple σ₃₂ σ₂₁ σ₃₁]
    (e : M₁ ≃ₛₗ[σ₁₂] M₂) (e' : M₂ ≃ₛₗ[σ₂₃] M₃) :
    (e.trans e' : M₁ ≃ₛₗ[σ₁₃] M₃).symm = e'.symm.trans e.symm := by
  obtain ⟨S, rfl, rfl, rfl, rfl, rfl, rfl⟩ := row3_iff.1 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact trans_symm e e'

end

section Fields

attribute [local instance] ringHomCompTripleOrder
attribute [-instance] threeSemiring

variable {K₁ K₂ K₃ : Type u} [i₁ : NontriviallyNormedField K₁] [i₂ : NontriviallyNormedField K₂] [i₃ : NontriviallyNormedField K₃]
  {σ₁₂ : K₁ →+* K₂} {σ₂₃ : K₂ →+* K₃} {σ₁₃ : K₁ →+* K₃} {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G] [NormedSpace K₁ E] [NormedSpace K₂ F] [NormedSpace K₃ G]

/-- Three normed fields are a family of normed fields. Each kind of ring needs this once, as `threeSemiring` does it for semirings.
That one is switched off here, because Lean would try it first. -/
local instance threeField : ∀ i, NontriviallyNormedField (three K₁ K₂ K₃ i) | .one => i₁ | .two => i₂ | .three => i₃

/-- `ContinuousLinearMap.opNorm_comp_le` -/
example [h : RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃] (f : E →SL[σ₁₂] F) (g : F →SL[σ₂₃] G) :
    ‖(g.comp f : E →SL[σ₁₃] G)‖ ≤ ‖g‖ * ‖f‖ := by
  obtain ⟨S, rfl, rfl, rfl⟩ := (ringHomCompTriple_iff_family (R := three K₁ K₂ K₃)).1 h
  exact opNorm_comp_le f g

end Fields

end Originals

/-! ## Using them -/

section Use

/-- Mathlib's theorems apply to a system as they are, because Lean finds the third homomorphism of a system by itself. -/
example {I : Type*} [Preorder I] {R : I → Type*} [∀ i, Semiring (R i)] {S : RingSystem R} {i j k : I} {hij : i ≤ j} {hjk : j ≤ k}
    {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module (R i) M₁] [Module (R j) M₂] [Module (R k) M₃]
    (f : M₁ →ₛₗ[S.map hij] M₂) {g : M₂ →ₛₗ[S.map hjk] M₃} (hg : LinearMap.ker g = ⊥) :
    LinearMap.ker (g.comp f) = LinearMap.ker f :=
  LinearMap.ker_comp_of_ker_eq_bot f hg

/-- The other way round, Lean does not see by itself that particular rings form a system. Here `f` and `g` are conjugate-linear maps between
complex vector spaces, so all three rings are `ℂ`, and the homomorphisms are conjugation, conjugation and the identity. The general theorem
does not apply, and Mathlib's does. -/
example {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module ℂ M₁] [Module ℂ M₂] [Module ℂ M₃]
    (f : M₁ →ₛₗ[starRingEnd ℂ] M₂) (g : M₂ →ₛₗ[starRingEnd ℂ] M₃) :
    LinearMap.range (g.comp f : M₁ →ₗ[ℂ] M₃) = (LinearMap.range f).map g := by
  fail_if_success exact range_comp f g
  fail_if_success rw [range_comp]
  exact LinearMap.range_comp f g

end Use

end Paclib.Rings
