/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Probability.Martingale.Basic

/-!
# The shared part of submartingales and supermartingales

Mathlib defines `Submartingale` and `Supermartingale` as three conditions each: the process is
strongly adapted, it satisfies an inequality on conditional expectations, and it is integrable at
every time. The first and the last are the same in both. `AdaptedIntegrable` states them once.

## Main definitions

* `Paclib.AdaptedIntegrable ℱ f μ`: `f` is strongly adapted to `ℱ` and every `f i` is integrable.

## Links to Mathlib

* `submartingale_iff`, `supermartingale_iff`: each is the shared part and its own inequality.
* `martingale_iff`: the same for `Martingale`, where Mathlib leaves integrability out of the
  definition because it follows from the rest.

## Proved once

`AdaptedIntegrable` is closed under `+`, `-`, `•` and almost-everywhere equality. Mathlib proves
this inside each lemma about sub- and supermartingales. The last section derives some of them, with
Mathlib's statements, from the shared versions.
-/

open Filter MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace Paclib

section Shared

variable {Ω E ι : Type*} [Preorder ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] {f g : ι → Ω → E} {ℱ : Filtration ι m0}

/-- A process that is strongly adapted to a filtration and integrable at every time. This is what
`MeasureTheory.Submartingale` and `MeasureTheory.Supermartingale` have in common. -/
structure AdaptedIntegrable (ℱ : Filtration ι m0) (f : ι → Ω → E) (μ : Measure Ω) : Prop where
  stronglyAdapted : StronglyAdapted ℱ f
  integrable (i : ι) : Integrable (f i) μ

namespace AdaptedIntegrable

theorem stronglyMeasurable (hf : AdaptedIntegrable ℱ f μ) (i : ι) :
    StronglyMeasurable[ℱ i] (f i) :=
  hf.stronglyAdapted i

theorem congr (hf : AdaptedIntegrable ℱ f μ) (hg : StronglyAdapted ℱ g)
    (h_eq : ∀ i, f i =ᵐ[μ] g i) : AdaptedIntegrable ℱ g μ :=
  ⟨hg, fun i => (integrable_congr (h_eq i)).mp (hf.integrable i)⟩

theorem add (hf : AdaptedIntegrable ℱ f μ) (hg : AdaptedIntegrable ℱ g μ) :
    AdaptedIntegrable ℱ (f + g) μ :=
  ⟨hf.stronglyAdapted.add hg.stronglyAdapted, fun i => (hf.integrable i).add (hg.integrable i)⟩

theorem neg (hf : AdaptedIntegrable ℱ f μ) : AdaptedIntegrable ℱ (-f) μ :=
  ⟨hf.stronglyAdapted.neg, fun i => (hf.integrable i).neg⟩

theorem sub (hf : AdaptedIntegrable ℱ f μ) (hg : AdaptedIntegrable ℱ g μ) :
    AdaptedIntegrable ℱ (f - g) μ := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul [NormedSpace ℝ E] (c : ℝ) (hf : AdaptedIntegrable ℱ f μ) :
    AdaptedIntegrable ℱ (c • f) μ :=
  ⟨hf.stronglyAdapted.smul c, fun i => (hf.integrable i).smul c⟩

end AdaptedIntegrable

end Shared

variable {Ω E ι : Type*} [Preorder ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ι → Ω → E} {ℱ : Filtration ι m0}

/-! ### Links to `Submartingale`, `Supermartingale` and `Martingale` -/

theorem submartingale_iff [LE E] :
    Submartingale f ℱ μ ↔
      AdaptedIntegrable ℱ f μ ∧ ∀ i j, i ≤ j → f i ≤ᵐ[μ] μ[f j | ℱ i] :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

theorem supermartingale_iff [LE E] :
    Supermartingale f ℱ μ ↔
      AdaptedIntegrable ℱ f μ ∧ ∀ i j, i ≤ j → μ[f j | ℱ i] ≤ᵐ[μ] f i :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

theorem martingale_iff [CompleteSpace E] :
    Martingale f ℱ μ ↔
      AdaptedIntegrable ℱ f μ ∧ ∀ i j, i ≤ j → μ[f j | ℱ i] =ᵐ[μ] f i :=
  ⟨fun h => ⟨⟨h.1, h.integrable⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem Submartingale.adaptedIntegrable [LE E] (hf : Submartingale f ℱ μ) :
    AdaptedIntegrable ℱ f μ :=
  (submartingale_iff.1 hf).1

theorem Supermartingale.adaptedIntegrable [LE E] (hf : Supermartingale f ℱ μ) :
    AdaptedIntegrable ℱ f μ :=
  (supermartingale_iff.1 hf).1

/-! ### Mathlib's lemmas, from the shared part

Each `example` checks that the statement is Mathlib's. What is left in the proofs below is the
inequality, which is the part that differs. -/

theorem Submartingale.stronglyMeasurable [LE E] (hf : Submartingale f ℱ μ) (i : ι) :
    StronglyMeasurable[ℱ i] (f i) :=
  (Submartingale.adaptedIntegrable hf).stronglyMeasurable i

theorem Supermartingale.stronglyMeasurable [LE E] (hf : Supermartingale f ℱ μ) (i : ι) :
    StronglyMeasurable[ℱ i] (f i) :=
  (Supermartingale.adaptedIntegrable hf).stronglyMeasurable i

variable [CompleteSpace E]

theorem Submartingale.congr [LE E] (hf : Submartingale f ℱ μ) (hg : StronglyAdapted ℱ g)
    (h_eq : ∀ t, f t =ᵐ[μ] g t) : Submartingale g ℱ μ := by
  have shared := (Submartingale.adaptedIntegrable hf).congr hg h_eq
  refine submartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  exact (eventuallyLE_congr (h_eq i) (condExp_congr_ae (h_eq j))).mp (hf.ae_le_condExp hij)

theorem Supermartingale.congr [LE E] (hf : Supermartingale f ℱ μ) (hg : StronglyAdapted ℱ g)
    (h_eq : ∀ t, f t =ᵐ[μ] g t) : Supermartingale g ℱ μ := by
  have shared := (Supermartingale.adaptedIntegrable hf).congr hg h_eq
  refine supermartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  exact (eventuallyLE_congr (condExp_congr_ae (h_eq j)) (h_eq i)).mp (hf.condExp_ae_le hij)

theorem Submartingale.add [Preorder E] [AddLeftMono E] (hf : Submartingale f ℱ μ)
    (hg : Submartingale g ℱ μ) : Submartingale (f + g) ℱ μ := by
  have shared := (Submartingale.adaptedIntegrable hf).add (Submartingale.adaptedIntegrable hg)
  refine submartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  refine EventuallyLE.trans ?_ (condExp_add (hf.integrable j) (hg.integrable j) _).symm.le
  filter_upwards [hf.ae_le_condExp hij, hg.ae_le_condExp hij] with _ h₁ h₂
  exact add_le_add h₁ h₂

theorem Supermartingale.add [Preorder E] [AddLeftMono E] (hf : Supermartingale f ℱ μ)
    (hg : Supermartingale g ℱ μ) : Supermartingale (f + g) ℱ μ := by
  have shared := (Supermartingale.adaptedIntegrable hf).add (Supermartingale.adaptedIntegrable hg)
  refine supermartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  refine (condExp_add (hf.integrable j) (hg.integrable j) _).le.trans ?_
  filter_upwards [hf.condExp_ae_le hij, hg.condExp_ae_le hij] with _ h₁ h₂
  exact add_le_add h₁ h₂

theorem Submartingale.neg [Preorder E] [AddLeftMono E] (hf : Submartingale f ℱ μ) :
    Supermartingale (-f) ℱ μ := by
  have shared := (Submartingale.adaptedIntegrable hf).neg
  refine supermartingale_iff.2 ⟨shared, fun i j hij => (condExp_neg ..).le.trans ?_⟩
  filter_upwards [hf.ae_le_condExp hij] with _ _
  simpa

theorem Supermartingale.neg [Preorder E] [AddLeftMono E] (hf : Supermartingale f ℱ μ) :
    Submartingale (-f) ℱ μ := by
  have shared := (Supermartingale.adaptedIntegrable hf).neg
  refine submartingale_iff.2 ⟨shared, fun i j hij => EventuallyLE.trans ?_ (condExp_neg ..).symm.le⟩
  filter_upwards [hf.condExp_ae_le hij] with _ _
  simpa

example : type_of% @MeasureTheory.Submartingale.stronglyMeasurable :=
  @Submartingale.stronglyMeasurable
example : type_of% @MeasureTheory.Supermartingale.stronglyMeasurable :=
  @Supermartingale.stronglyMeasurable
example : type_of% @MeasureTheory.Submartingale.congr := @Submartingale.congr
example : type_of% @MeasureTheory.Supermartingale.congr := @Supermartingale.congr
example : type_of% @MeasureTheory.Submartingale.add := @Submartingale.add
example : type_of% @MeasureTheory.Supermartingale.add := @Supermartingale.add
example : type_of% @MeasureTheory.Submartingale.neg := @Submartingale.neg
example : type_of% @MeasureTheory.Supermartingale.neg := @Supermartingale.neg

end Paclib
