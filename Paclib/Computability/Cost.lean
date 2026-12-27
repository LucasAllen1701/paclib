/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Defs

/-!
# What can be computed at a given cost

"A circuit of size at most `s` computes `f`", "a decision tree of depth at most `d` computes `f`" and "`U` is a product of at
most `s` gates" have one form: some object of cost at most `s` computes `f`. The kind of object, its cost and what it
computes are variables here.

`generalize_decl` wrote this definition from `Complexity.HasDecisionTree` and `Shared.Quantum.IsProductOf` in the crypto-notes
library. The links are in `CaseStudies/CryptoNotes/Families.lean`.

## Main definitions

* `Paclib.HasCostLE cost Computes f s`: some `x` has `cost x ≤ s` and `Computes x f`.

## Proved once

* `HasCostLE.mono`: a larger cost is allowed.
* `HasCostLE.simulate`: if the objects of one kind can be imitated by those of another, a bound on the cost carries over.
* `exists_forall_hasCostLE_iff_le`: what can be computed at all has a least cost, its complexity.
-/

namespace Paclib

variable {A A' B B' K K' : Type*} {cost : A → K} {Computes : A → B → Prop} {f : B} {s t : K}

/-- Some object of cost at most `s` computes `f`. -/
def HasCostLE [LE K] (cost : A → K) (Computes : A → B → Prop) (f : B) (s : K) : Prop := ∃ x, cost x ≤ s ∧ Computes x f

namespace HasCostLE

theorem mono [Preorder K] (h : HasCostLE cost Computes f s) (hst : s ≤ t) : HasCostLE cost Computes f t :=
  h.imp fun _ hx => ⟨hx.1.trans hst, hx.2⟩

/-- If each object that computes `f` can be imitated by one of another kind that computes `f'`, at a cost that grows by
`φ`, then a bound on the cost of `f` gives one for `f'`. -/
theorem simulate [Preorder K] [Preorder K'] {cost' : A' → K'} {Computes' : A' → B' → Prop} {f' : B'} {φ : K → K'}
    (h : HasCostLE cost Computes f s) (hφ : Monotone φ)
    (step : ∀ x, Computes x f → HasCostLE cost' Computes' f' (φ (cost x))) : HasCostLE cost' Computes' f' (φ s) :=
  let ⟨x, hx, hf⟩ := h
  (step x hf).mono (hφ hx)

end HasCostLE

/-- What can be computed at all has a least cost `m`, and exactly the bounds from `m` on suffice. -/
theorem exists_forall_hasCostLE_iff_le {cost : A → ℕ} (h : ∃ x, Computes x f) : ∃ m, ∀ s, HasCostLE cost Computes f s ↔ m ≤ s := by
  have h_nonempty_setOf_hasCostLE : {s | HasCostLE cost Computes f s}.Nonempty := h.imp' cost fun x hx => ⟨x, le_rfl, hx⟩
  show ∃ m, ∀ s, HasCostLE cost Computes f s ↔ m ≤ s
  exact ⟨sInf {s | HasCostLE cost Computes f s}, fun s => ⟨fun hs => Nat.sInf_le hs, (Nat.sInf_mem h_nonempty_setOf_hasCostLE).mono⟩⟩

end Paclib
