/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Floor.Div

/-!
# The shared part of `FloorDiv` and `CeilDiv`

Mathlib's classes `FloorDiv` (division rounded down) and `CeilDiv` (division rounded up) each have
an operation and three laws. The first law differs: the operation is a right adjoint of `a • ·` in
one and a left adjoint in the other. The other two laws are the same up to renaming the operation.
`IsRoundedDiv` states those two once.

## Main definitions

* `Paclib.IsRoundedDiv div`: `div b a = 0` whenever `a ≤ 0` or `b = 0`.

## Links to Mathlib

* `Paclib.FloorDiv.isRoundedDiv_floorDiv` and `Paclib.CeilDiv.isRoundedDiv_ceilDiv`: both operations satisfy it.
* `Paclib.FloorDiv.ofIsRoundedDiv` and `Paclib.CeilDiv.ofIsRoundedDiv`: conversely, the shared part
  and the adjunction give back Mathlib's class.

## Proved once

* `IsRoundedDiv.zero_right`, from which Mathlib's `floorDiv_zero` and `ceilDiv_zero` follow
  (checked by examples at the end).
* `IsRoundedDiv.pi` and `IsRoundedDiv.mapRange`, which are the two shared laws of Mathlib's `Pi` and
  `Finsupp` instances of both classes.
-/

namespace Paclib

variable {ι α β : Type*}

/-- An operation `div b a` that is zero when `a ≤ 0` and when `b = 0`. This is what division
rounded down (`FloorDiv`) and division rounded up (`CeilDiv`) have in common. -/
structure IsRoundedDiv [LE α] [Zero α] [Zero β] (div : β → α → β) : Prop where
  /-- Dividing by something nonpositive gives zero. -/
  of_nonpos ⦃a : α⦄ : a ≤ 0 → ∀ b, div b a = 0
  /-- Dividing zero gives zero. -/
  zero_left (a : α) : div 0 a = 0

namespace IsRoundedDiv

/-- Dividing by zero gives zero. -/
theorem zero_right [Preorder α] [Zero α] [Zero β] {div : β → α → β} (h : IsRoundedDiv div)
    (b : β) : div b 0 = 0 :=
  h.of_nonpos le_rfl b

/-- A nonzero quotient has a positive divisor. -/
theorem pos_of_ne_zero [LinearOrder α] [Zero α] [Zero β] {div : β → α → β}
    (h : IsRoundedDiv div) {a : α} {b : β} (hab : div b a ≠ 0) : 0 < a :=
  not_le.1 fun ha => hab (h.of_nonpos ha b)

/-- Dividing a function pointwise. -/
theorem pi [LE α] [Zero α] {π : ι → Type*} [∀ i, Zero (π i)] {div : ∀ i, π i → α → π i}
    (h : ∀ i, IsRoundedDiv (div i)) :
    IsRoundedDiv fun (f : ∀ i, π i) (a : α) i => div i (f i) a where
  of_nonpos _ ha f := funext fun i => (h i).of_nonpos ha (f i)
  zero_left a := funext fun i => (h i).zero_left a

/-- Dividing a finitely supported function pointwise. -/
theorem mapRange [LE α] [Zero α] [Zero β] {div : β → α → β} (h : IsRoundedDiv div) :
    IsRoundedDiv fun (f : ι →₀ β) (a : α) => f.mapRange (div · a) (h.zero_left a) where
  of_nonpos _ ha f := Finsupp.ext fun i => h.of_nonpos ha (f i)
  zero_left a := Finsupp.ext fun _ => h.zero_left a

end IsRoundedDiv

/-! ### Links to `FloorDiv` and `CeilDiv` -/

section Links

variable [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β] [PartialOrder β] [SMulZeroClass α β]

variable (α β) in
theorem FloorDiv.isRoundedDiv_floorDiv [FloorDiv α β] :
    IsRoundedDiv (fun (b : β) (a : α) => b ⌊/⌋ a) where
  of_nonpos _ ha b := floorDiv_of_nonpos ha b
  zero_left a := zero_floorDiv a

variable (α β) in
theorem CeilDiv.isRoundedDiv_ceilDiv [CeilDiv α β] :
    IsRoundedDiv (fun (b : β) (a : α) => b ⌈/⌉ a) where
  of_nonpos _ ha b := ceilDiv_of_nonpos ha b
  zero_left a := zero_ceilDiv a

/-- `FloorDiv` is the shared part and a right adjoint of `a • ·`. -/
abbrev FloorDiv.ofIsRoundedDiv {div : β → α → β} (h : IsRoundedDiv div)
    (gc : ∀ ⦃a : α⦄, 0 < a → GaloisConnection (a • · : β → β) (div · a)) : FloorDiv α β where
  floorDiv := div
  floorDiv_gc := gc
  floorDiv_nonpos := h.of_nonpos
  zero_floorDiv := h.zero_left

/-- `CeilDiv` is the shared part and a left adjoint of `a • ·`. -/
abbrev CeilDiv.ofIsRoundedDiv {div : β → α → β} (h : IsRoundedDiv div)
    (gc : ∀ ⦃a : α⦄, 0 < a → GaloisConnection (div · a) (a • · : β → β)) : CeilDiv α β where
  ceilDiv := div
  ceilDiv_gc := gc
  ceilDiv_nonpos := h.of_nonpos
  zero_ceilDiv := h.zero_left

end Links

/-! ### Mathlib's lemmas and instances, from the shared part

Each `example` proves Mathlib's statement from the shared part, or checks that the instance is
Mathlib's. They are examples, not theorems, because `exact?` proves them from Mathlib (the exact?
rule, SPEC §9.1): paclib does not restate them. -/

section Originals

variable [AddCommMonoid α] [PartialOrder α] [AddCommMonoid β] [PartialOrder β] [SMulZeroClass α β]

example : type_of% @floorDiv_zero := by
  intros; exact (FloorDiv.isRoundedDiv_floorDiv _ _).zero_right _

example : type_of% @ceilDiv_zero := by
  intros; exact (CeilDiv.isRoundedDiv_ceilDiv _ _).zero_right _

variable {π : ι → Type*} [∀ i, AddCommMonoid (π i)] [∀ i, PartialOrder (π i)]
  [∀ i, SMulZeroClass α (π i)]

example [∀ i, FloorDiv α (π i)] :
    (Pi.instFloorDiv : FloorDiv α (∀ i, π i)) =
      FloorDiv.ofIsRoundedDiv (.pi fun i => FloorDiv.isRoundedDiv_floorDiv α (π i))
        fun _ ha _ _ => forall_congr' fun _ => gc_floorDiv_smul ha _ _ :=
  rfl

example [∀ i, CeilDiv α (π i)] :
    (Pi.instCeilDiv : CeilDiv α (∀ i, π i)) =
      CeilDiv.ofIsRoundedDiv (.pi fun i => CeilDiv.isRoundedDiv_ceilDiv α (π i))
        fun _ ha _ _ => forall_congr' fun _ => gc_smul_ceilDiv ha _ _ :=
  rfl

example [FloorDiv α β] :
    (Finsupp.instFloorDiv : FloorDiv α (ι →₀ β)) =
      FloorDiv.ofIsRoundedDiv (FloorDiv.isRoundedDiv_floorDiv α β).mapRange
        fun _ ha f _ => forall_congr' fun i => gc_floorDiv_smul ha (f i) _ :=
  rfl

example [CeilDiv α β] :
    (Finsupp.instCeilDiv : CeilDiv α (ι →₀ β)) =
      CeilDiv.ofIsRoundedDiv (CeilDiv.isRoundedDiv_ceilDiv α β).mapRange
        fun _ ha f _ => forall_congr' fun i => gc_smul_ceilDiv ha (f i) _ :=
  rfl

end Originals

end Paclib
