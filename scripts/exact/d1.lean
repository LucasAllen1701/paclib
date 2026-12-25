-- The exact? rule (SPEC §9.1) on the lemmas of paclib's D1 modules: their definitions are copied,
-- their lemmas are not, so `exact?` sees Mathlib and nothing else. Run with
-- `lake env lean scripts/exact/d1.lean`; every `exact?` that succeeds is a lemma that is not kept.

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic

set_option maxHeartbeats 1000000

open Filter MeasureTheory
open scoped MeasureTheory ProbabilityTheory

namespace T

variable {ι α β : Type*}

structure IsRoundedDiv [LE α] [Zero α] [Zero β] (div : β → α → β) : Prop where
  of_nonpos ⦃a : α⦄ : a ≤ 0 → ∀ b, div b a = 0
  zero_left (a : α) : div 0 a = 0

example [Preorder α] [Zero α] [Zero β] {div : β → α → β} (h : IsRoundedDiv div)
    (b : β) : div b 0 = 0 := by exact? -- zero_right
example [LinearOrder α] [Zero α] [Zero β] {div : β → α → β}
    (h : IsRoundedDiv div) {a : α} {b : β} (hab : div b a ≠ 0) : 0 < a := by exact? -- pos_of_ne_zero
example [LE α] [Zero α] {π : ι → Type*} [∀ i, Zero (π i)] {div : ∀ i, π i → α → π i}
    (h : ∀ i, IsRoundedDiv (div i)) :
    IsRoundedDiv fun (f : ∀ i, π i) (a : α) i => div i (f i) a := by exact? -- pi
example [LE α] [Zero α] [Zero β] {div : β → α → β} (h : IsRoundedDiv div) :
    IsRoundedDiv fun (f : ι →₀ β) (a : α) => f.mapRange (div · a) (h.zero_left a) := by exact? -- finsupp

section
variable [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β] [PartialOrder β] [SMulZeroClass α β]
example [FloorDiv α β] : IsRoundedDiv (fun (b : β) (a : α) => b ⌊/⌋ a) := by exact? -- FloorDiv.isRoundedDiv
example [CeilDiv α β] : IsRoundedDiv (fun (b : β) (a : α) => b ⌈/⌉ a) := by exact? -- CeilDiv.isRoundedDiv
example [FloorDiv α β] (b : β) : b ⌊/⌋ (0 : α) = 0 := by exact? -- floorDiv_zero
example [CeilDiv α β] (b : β) : b ⌈/⌉ (0 : α) = 0 := by exact? -- ceilDiv_zero
end

section
variable {Ω E ι : Type*} [Preorder ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] {f g : ι → Ω → E} {ℱ : Filtration ι m0}

structure AdaptedIntegrable (ℱ : Filtration ι m0) (f : ι → Ω → E) (μ : Measure Ω) : Prop where
  stronglyAdapted : StronglyAdapted ℱ f
  integrable (i : ι) : Integrable (f i) μ

example (hf : AdaptedIntegrable ℱ f μ) (i : ι) : StronglyMeasurable[ℱ i] (f i) := by exact? -- AdaptedIntegrable.stronglyMeasurable
example (hf : AdaptedIntegrable ℱ f μ) (hg : StronglyAdapted ℱ g)
    (h_eq : ∀ i, f i =ᵐ[μ] g i) : AdaptedIntegrable ℱ g μ := by exact? -- AdaptedIntegrable.congr
example (hf : AdaptedIntegrable ℱ f μ) (hg : AdaptedIntegrable ℱ g μ) :
    AdaptedIntegrable ℱ (f + g) μ := by exact? -- AdaptedIntegrable.add
example (hf : AdaptedIntegrable ℱ f μ) : AdaptedIntegrable ℱ (-f) μ := by exact? -- AdaptedIntegrable.neg
example (hf : AdaptedIntegrable ℱ f μ) (hg : AdaptedIntegrable ℱ g μ) :
    AdaptedIntegrable ℱ (f - g) μ := by exact? -- AdaptedIntegrable.sub
example [NormedSpace ℝ E] (c : ℝ) (hf : AdaptedIntegrable ℱ f μ) :
    AdaptedIntegrable ℱ (c • f) μ := by exact? -- AdaptedIntegrable.smul

variable [NormedSpace ℝ E]
example [LE E] : Submartingale f ℱ μ ↔
      AdaptedIntegrable ℱ f μ ∧ ∀ i j, i ≤ j → f i ≤ᵐ[μ] μ[f j | ℱ i] := by exact? -- submartingale_iff
example [LE E] : Supermartingale f ℱ μ ↔
      AdaptedIntegrable ℱ f μ ∧ ∀ i j, i ≤ j → μ[f j | ℱ i] ≤ᵐ[μ] f i := by exact? -- supermartingale_iff
example [CompleteSpace E] : Martingale f ℱ μ ↔
      AdaptedIntegrable ℱ f μ ∧ ∀ i j, i ≤ j → μ[f j | ℱ i] =ᵐ[μ] f i := by exact? -- martingale_iff
example [LE E] (hf : Submartingale f ℱ μ) : AdaptedIntegrable ℱ f μ := by exact? -- Submartingale.adaptedIntegrable
example [LE E] (hf : Supermartingale f ℱ μ) : AdaptedIntegrable ℱ f μ := by exact? -- Supermartingale.adaptedIntegrable
example [LE E] (hf : Submartingale f ℱ μ) (i : ι) : StronglyMeasurable[ℱ i] (f i) := by exact? -- Submartingale.stronglyMeasurable
example [LE E] (hf : Supermartingale f ℱ μ) (i : ι) : StronglyMeasurable[ℱ i] (f i) := by exact? -- Supermartingale.stronglyMeasurable
variable [CompleteSpace E]
example [LE E] (hf : Submartingale f ℱ μ) (hg : StronglyAdapted ℱ g)
    (h_eq : ∀ t, f t =ᵐ[μ] g t) : Submartingale g ℱ μ := by exact? -- Submartingale.congr
example [LE E] (hf : Supermartingale f ℱ μ) (hg : StronglyAdapted ℱ g)
    (h_eq : ∀ t, f t =ᵐ[μ] g t) : Supermartingale g ℱ μ := by exact? -- Supermartingale.congr
example [Preorder E] [AddLeftMono E] (hf : Submartingale f ℱ μ)
    (hg : Submartingale g ℱ μ) : Submartingale (f + g) ℱ μ := by exact? -- Submartingale.add
example [Preorder E] [AddLeftMono E] (hf : Supermartingale f ℱ μ)
    (hg : Supermartingale g ℱ μ) : Supermartingale (f + g) ℱ μ := by exact? -- Supermartingale.add
example [Preorder E] [AddLeftMono E] (hf : Submartingale f ℱ μ) :
    Supermartingale (-f) ℱ μ := by exact? -- Submartingale.neg
example [Preorder E] [AddLeftMono E] (hf : Supermartingale f ℱ μ) :
    Submartingale (-f) ℱ μ := by exact? -- Supermartingale.neg
end
end T
