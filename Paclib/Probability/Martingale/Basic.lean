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

`AdaptedIntegrable` is closed under `+`, finite sums, `-`, `•` and almost-everywhere equality. Mathlib proves
this inside each lemma about sub- and supermartingales. The examples at the end derive some of
them, with Mathlib's statements, from the shared versions.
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

theorem sum {κ : Type*} {f : κ → ι → Ω → E} {s : Finset κ} (hf : ∀ k ∈ s, AdaptedIntegrable ℱ (f k) μ) :
    AdaptedIntegrable ℱ (∑ k ∈ s, f k) μ :=
  Finset.sum_induction _ (AdaptedIntegrable ℱ · μ) (fun _ _ => add)
    ⟨fun _ => stronglyMeasurable_zero, fun _ => integrable_zero ..⟩ hf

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

theorem MeasureTheory.Submartingale.adaptedIntegrable [LE E] (hf : Submartingale f ℱ μ) :
    AdaptedIntegrable ℱ f μ :=
  (submartingale_iff.1 hf).1

theorem MeasureTheory.Supermartingale.adaptedIntegrable [LE E] (hf : Supermartingale f ℱ μ) :
    AdaptedIntegrable ℱ f μ :=
  (supermartingale_iff.1 hf).1

/-! ### Mathlib's lemmas, from the shared part

Each `example` proves Mathlib's statement, with the shared part doing the strong adaptedness and
the integrability. What is left in each proof is the inequality, which is the part that differs.
They are examples, not theorems, because `exact?` proves them from Mathlib (the exact? rule,
SPEC §9.1): paclib does not restate them. -/

example : type_of% @MeasureTheory.Submartingale.stronglyMeasurable := by
  intros; rename_i hf i
  exact (MeasureTheory.Submartingale.adaptedIntegrable hf).stronglyMeasurable i

example : type_of% @MeasureTheory.Supermartingale.stronglyMeasurable := by
  intros; rename_i hf i
  exact (MeasureTheory.Supermartingale.adaptedIntegrable hf).stronglyMeasurable i

example : type_of% @MeasureTheory.Submartingale.congr := by
  intros; rename_i hf hg h_eq
  have shared := (MeasureTheory.Submartingale.adaptedIntegrable hf).congr hg h_eq
  refine submartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  exact (eventuallyLE_congr (h_eq i) (condExp_congr_ae (h_eq j))).mp (hf.ae_le_condExp hij)

example : type_of% @MeasureTheory.Supermartingale.congr := by
  intros; rename_i hf hg h_eq
  have shared := (MeasureTheory.Supermartingale.adaptedIntegrable hf).congr hg h_eq
  refine supermartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  exact (eventuallyLE_congr (condExp_congr_ae (h_eq j)) (h_eq i)).mp (hf.condExp_ae_le hij)

example : type_of% @MeasureTheory.Submartingale.add := by
  intros; rename_i hf hg
  have shared := (MeasureTheory.Submartingale.adaptedIntegrable hf).add (MeasureTheory.Submartingale.adaptedIntegrable hg)
  refine submartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  refine EventuallyLE.trans ?_ (condExp_add (hf.integrable j) (hg.integrable j) _).symm.le
  filter_upwards [hf.ae_le_condExp hij, hg.ae_le_condExp hij] with _ h₁ h₂
  exact add_le_add h₁ h₂

example : type_of% @MeasureTheory.Supermartingale.add := by
  intros; rename_i hf hg
  have shared := (MeasureTheory.Supermartingale.adaptedIntegrable hf).add (MeasureTheory.Supermartingale.adaptedIntegrable hg)
  refine supermartingale_iff.2 ⟨shared, fun i j hij => ?_⟩
  refine (condExp_add (hf.integrable j) (hg.integrable j) _).le.trans ?_
  filter_upwards [hf.condExp_ae_le hij, hg.condExp_ae_le hij] with _ h₁ h₂
  exact add_le_add h₁ h₂

example : type_of% @MeasureTheory.Submartingale.neg := by
  intros; rename_i hf
  have shared := (MeasureTheory.Submartingale.adaptedIntegrable hf).neg
  refine supermartingale_iff.2 ⟨shared, fun i j hij => (condExp_neg ..).le.trans ?_⟩
  filter_upwards [hf.ae_le_condExp hij] with _ _
  simpa

example : type_of% @MeasureTheory.Supermartingale.neg := by
  intros; rename_i hf
  have shared := (MeasureTheory.Supermartingale.adaptedIntegrable hf).neg
  refine submartingale_iff.2 ⟨shared, fun i j hij => EventuallyLE.trans ?_ (condExp_neg ..).symm.le⟩
  filter_upwards [hf.condExp_ae_le hij] with _ _
  simpa

end Paclib
