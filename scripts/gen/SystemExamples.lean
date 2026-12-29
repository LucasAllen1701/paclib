import CaseStudies.Bundles.Semilinear
import Paclib.Tactic.Gen.Classes
import Paclib.Tactic.Gen.System

/-!
# Examples for theorems about systems of rings, and for weaker classes (docs/bundles.md §8, docs/existing-tools.md §7)

  lake build CaseStudies.Bundles.Semilinear Paclib.Tactic.Gen.System Paclib.Tactic.Gen.Classes && lake env lean scripts/gen/SystemExamples.lean

The tool writes the five theorems that `CaseStudies/Bundles/Semilinear.lean` has by hand. Each `example` has the statement that was written by hand, and its proof
is the theorem of the tool.
-/

namespace Paclib.SystemExamples

generalize_decl ker_comp_of_ker_eq_bot := LinearMap.ker_comp_of_ker_eq_bot over RingSystem
generalize_decl range_comp := LinearMap.range_comp over RingSystem
generalize_decl opNorm_comp_le := ContinuousLinearMap.opNorm_comp_le over RingSystem
generalize_decl toLinearMap_symm_comp_eq := LinearEquiv.toLinearMap_symm_comp_eq over RingSystem
generalize_decl trans_symm := LinearEquiv.trans_symm over RingSystem

section Rings

variable {I : Type*} [Preorder I] {R : I → Type*} [∀ i, Semiring (R i)] {S : RingSystem R} {i j k : I} {hij : i ≤ j} {hjk : j ≤ k}
  {hki : k ≤ i} {hkj : k ≤ j} {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
  [Module (R i) M₁] [Module (R j) M₂] [Module (R k) M₃]

/-! ## The statements that were written by hand -/

example (f : M₁ →ₛₗ[S.map hij] M₂) {g : M₂ →ₛₗ[S.map hjk] M₃} (hg : LinearMap.ker g = ⊥) : LinearMap.ker (g.comp f) = LinearMap.ker f :=
  ker_comp_of_ker_eq_bot f hg

example [RingHomSurjective (S.map hij)] [RingHomSurjective (S.map hjk)] (f : M₁ →ₛₗ[S.map hij] M₂) (g : M₂ →ₛₗ[S.map hjk] M₃) :
    have : RingHomSurjective (S.map (hij.trans hjk)) := .comp (σ₁₂ := S.map hij) (σ₂₃ := S.map hjk)
    LinearMap.range (g.comp f) = (LinearMap.range f).map g :=
  range_comp f g

example [Fact (i ≤ j)] [hji : Fact (j ≤ i)] (e : M₁ ≃ₛₗ[S.map hij] M₂) (f : M₃ →ₛₗ[S.map hki] M₁) (g : M₃ →ₛₗ[S.map hkj] M₂) :
    e.symm.toLinearMap.comp g = f ↔ g = e.toLinearMap.comp f :=
  toLinearMap_symm_comp_eq (hji := hji.out) f g

example [h : ∀ i j : I, Fact (i ≤ j)] (e : M₁ ≃ₛₗ[S.map hij] M₂) (e' : M₂ ≃ₛₗ[S.map hjk] M₃) : (e.trans e').symm = e'.symm.trans e.symm :=
  trans_symm (hji := (h j i).out) (hkj := (h k j).out)

variable {K : I → Type*} [∀ i, NontriviallyNormedField (K i)] {T : RingSystem K} {E F G : Type*} [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [SeminormedAddCommGroup G] [NormedSpace (K i) E] [NormedSpace (K j) F] [NormedSpace (K k) G]

example [RingHomIsometric (T.map hij)] [RingHomIsometric (T.map hjk)] (f : E →SL[T.map hij] F) (g : F →SL[T.map hjk] G) :
    ‖g.comp f‖ ≤ ‖g‖ * ‖f‖ :=
  opNorm_comp_le g f

end Rings

/-! ## The way back to Mathlib's statements -/

universe u

example {R₁ R₂ R₃ : Type u} [Semiring R₁] [Semiring R₂] [Semiring R₃] {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃}
    [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R₁ M₁] [Module R₂ M₂]
    [Module R₃ M₃] (f : M₁ →ₛₗ[σ₁₂] M₂) {g : M₂ →ₛₗ[σ₂₃] M₃} (hg : LinearMap.ker g = ⊥) :
    LinearMap.ker (g.comp f : M₁ →ₛₗ[σ₁₃] M₃) = LinearMap.ker f :=
  ker_comp_of_ker_eq_bot.original f hg

/-- info: 'Paclib.SystemExamples.trans_symm.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trans_symm.original

/-! ## The text, with the proof of the original -/

/--
info: theorem trans_symm {I : Type*} [Preorder I] {R : I → Type*} [∀ i, Semiring (R i)] {S : RingSystem R} {i j k : I} {hij : i ≤ j}
    {hjk : j ≤ k} [∀ i j : I, Fact (i ≤ j)] {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    {module_M₁ : Module (R i) M₁} {module_M₂ : Module (R j) M₂} {module_M₃ : Module (R k) M₃} {e₁₂ : M₁ ≃ₛₗ[S.map hij] M₂}
    {e₂₃ : M₂ ≃ₛₗ[S.map hjk] M₃} : (e₁₂.trans e₂₃).symm = e₂₃.symm.trans e₁₂.symm := rfl

LinearEquiv.trans_symm is a case of it.
-/
#guard_msgs (whitespace := lax) in
#generalize LinearEquiv.trans_symm over RingSystem

/-! ## Theorems for which it does not work -/

variable {R₁ R₂ R₃ R₄ : Type u} [Semiring R₁] [Semiring R₂] [Semiring R₃] [Semiring R₄] {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₁₃ : R₁ →+* R₃}
  {σ₃₄ : R₃ →+* R₄} {σ₁₄ : R₁ →+* R₄}

/-- The last homomorphism need not be the composition of the others, so this says more than its form for a system. -/
theorem unrelated [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] (_ : σ₃₄ 1 = 1) (x : R₁) (h : σ₁₄ x = 0) : σ₁₄ (x + x) = 0 := by rw [map_add, h, add_zero]

/-- error: the homomorphisms need not form a system -/
#guard_msgs (error, substring := true) in
#generalize unrelated over RingSystem

theorem twoMaps {σ τ : R₁ →+* R₂} {σ' : R₂ →+* R₁} [RingHomInvPair σ σ'] (x : R₁) (h : σ x = τ x) : τ x = σ x := h.symm

/-- error: there are two homomorphisms between the same rings -/
#guard_msgs (error, substring := true) in
#generalize twoMaps over RingSystem

/-! ## Weaker classes on a type that is a variable already -/

theorem mul_apply_mem {n R : Type*} [Fintype n] [CommRing R] (M N : Matrix n n R) (s : Subsemiring R) (hM : ∀ i j, M i j ∈ s)
    (hN : ∀ i j, N i j ∈ s) (i j : n) : (M * N) i j ∈ s := by
  rw [Matrix.mul_apply]; exact s.sum_mem fun k _ => s.mul_mem (hM _ _) (hN _ _)

generalize_decl mul_apply_mem_gen := mul_apply_mem over R

example {n R : Type*} [Fintype n] [Semiring R] (M N : Matrix n n R) (s : Subsemiring R) (hM : ∀ i j, M i j ∈ s) (hN : ∀ i j, N i j ∈ s)
    (i j : n) : (M * N) i j ∈ s :=
  mul_apply_mem_gen R M N s hM hN i j

theorem mul_add_comm {A : Type*} [CommSemiring A] (a b c : A) : a * (b + c) + 1 = (c + b) * a + 1 := by ring

/-- error: the classes on `A` cannot be weaker -/
#guard_msgs (error, substring := true) in
#generalize mul_add_comm over A

end Paclib.SystemExamples
