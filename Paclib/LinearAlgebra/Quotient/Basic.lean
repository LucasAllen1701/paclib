/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.LinearAlgebra.Quotient.Basic`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- The class of `m` is in the span of the image of `s` exactly when `m` is in `K` plus the span of `s`. -/
theorem Submodule.mkQ_mem_span_image_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {K : Submodule R M} {s : Set M} {m : M} :
    K.mkQ m ∈ Submodule.span R (K.mkQ '' s) ↔ m ∈ K ⊔ Submodule.span R s := by
  rw [← Submodule.map_span, ← Submodule.mem_comap, Submodule.comap_map_mkQ]

/-- The image of `s` spans `M ⧸ K` exactly when `K` and `s` together span `M`. (Stacks: `Submodule.span_image_mkQ_eq_top_iff`) -/
theorem Submodule.span_image_mkQ_eq_top_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {K : Submodule R M} {s : Set M} :
    Submodule.span R (K.mkQ '' s) = ⊤ ↔ K ⊔ Submodule.span R s = ⊤ := by
  rw [← Submodule.map_span, Submodule.map_mkQ_eq_top]

/-- `N → M ⧸ K` is surjective exactly when `K` and the range of `N → M` together span `M`.
(Stacks: `top_le_range_sup_smul_top_of_surjective_comp_mkQ`, for `K = I • ⊤`) -/
theorem Submodule.mkQ_comp_surjective_iff {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {K : Submodule R M} {f : N →ₗ[R] M} : Function.Surjective (K.mkQ ∘ₗ f) ↔ K ⊔ LinearMap.range f = ⊤ := by
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top]

/-- `N → M ⧸ K` is zero exactly when the range of `N → M` lies in `K`. (Stacks: `Submodule.subtype_mkQ`, for the inclusion of `K`) -/
theorem Submodule.mkQ_comp_eq_zero_iff {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {K : Submodule R M} {f : N →ₗ[R] M} : K.mkQ ∘ₗ f = 0 ↔ LinearMap.range f ≤ K := by
  rw [← LinearMap.range_le_ker_iff, Submodule.ker_mkQ]

end Paclib
