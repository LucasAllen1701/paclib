/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/Stacks (commit d759079), Apache 2.0.
-/
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.RingTheory.Finiteness.Basic`

## From Stacks

The lemmas marked "Stacks" are adapted from the `StacksCore` part of AxiomMath's formalization of the Stacks project, which is under the
Apache 2.0 licence, as paclib is. `docs/stacks.md` says how they were chosen.
-/

namespace Paclib

/-- If every element of a finite module is moved into `K` by some element of `S`, one element of `S` moves all of them into `K`.
(Stacks: `LocalizedModule.exists_mem_subsingleton_away`, for `K = ⊥` and in the language of localizations) -/
theorem Submodule.exists_mem_forall_smul_mem {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module.Finite R M]
    {S : Submonoid R} {K : Submodule R M} (h : ∀ m : M, ∃ t ∈ S, t • m ∈ K) : ∃ t ∈ S, ∀ m : M, t • m ∈ K := by
  classical
  have h_prod_smul_mem (r : M → R) (hr : ∀ m, r m • m ∈ K) (s : Finset M) (m : M) (hm : m ∈ s) : (∏ x ∈ s, r x) • m ∈ K := by
    rw [← Finset.prod_erase_mul s r hm, mul_smul]
    exact K.smul_mem _ (hr m)
  have h_top_le (r : M → R) (hr : ∀ m, r m • m ∈ K) (s : Finset M) (hs : Submodule.span R (s : Set M) = ⊤) :
      ⊤ ≤ K.comap (LinearMap.lsmul R M (∏ x ∈ s, r x)) :=
    hs ▸ Submodule.span_le.2 (h_prod_smul_mem r hr s)
  have h_fg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  show ∃ t ∈ S, ∀ m : M, t • m ∈ K
  choose r hrS hr using h
  obtain ⟨s, hs⟩ := h_fg
  exact ⟨∏ x ∈ s, r x, S.prod_mem fun x _ => hrS x, fun _ => h_top_le r hr s hs trivial⟩

end Paclib
