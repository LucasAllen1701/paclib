/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Data.Fintype.Sort`

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Equiv _root_.Equiv.Perm in
/-- Exactly one permutation sorts an injective function.
(Tau Ceti: `Equiv.Perm.existsUnique_strictMono_comp`) -/
theorem Equiv.Perm.existsUnique_strictMono_comp {α β : Type*} [LinearOrder α] [Finite α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) : ∃! p : Perm α, StrictMono (f ∘ p) := by
  classical
  have := Fintype.ofFinite α
  let o : α ≃o Set.range f := (Fintype.orderIsoFinOfCardEq α rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq (Set.range f) (Set.card_range_of_injective hf))
  let p : Perm α := o.toEquiv.trans (Equiv.ofInjective f hf).symm
  have hp : StrictMono (f ∘ p) :=
    fun a b hab => by
      simpa [p, Equiv.apply_ofInjective_symm hf] using o.strictMono hab
  have hrange (q : Perm α) : Set.range (f ∘ q) = Set.range (f ∘ p) := by
    rw [Set.range_comp, Set.range_comp, q.range_eq_univ, p.range_eq_univ]
  show ∃! p : Perm α, StrictMono (f ∘ p)
  classical
  refine ⟨p, hp, fun q hq => Equiv.ext fun a => hf ?_⟩
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT hq hp).1 (hrange q)) a

end Paclib
