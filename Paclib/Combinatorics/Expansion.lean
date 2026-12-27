/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Algebra.Order.Ring.Defs

/-!
# Expansion

In an expander, every small set `S` has at least `c * |S|` neighbors. Other notions ask the same of the neighbors that only one
member of `S` has, or of the variables in a small set of clauses. What differs is the sets, their size and what is counted.

`generalize_decl` wrote this for `IsExpander` and `IsBoundaryExpander` of bipartite graphs, and for `CNF.Expands` and
`CNF.BoundaryExpands`, all from the crypto-notes library. The definition that covers both pairs is by hand. The links are in
`CaseStudies/CryptoNotes/Families.lean`.

## Main definitions

* `Paclib.ExpandsOn T size count r c`: every `S ∈ T` of size at most `r` has `c * size S ≤ count S`.

## Proved once

* `ExpandsOn.mono`: smaller sets and a smaller factor.
* `ExpandsOn.of_le`: counting more. This gives expansion from boundary expansion.
-/

namespace Paclib

variable {A K : Type*} [Semiring K] [PartialOrder K] {T : Set A} {size count count' : A → K} {r r' c c' : K}

/-- Every `S ∈ T` of size at most `r` has a count of at least `c * size S`. -/
def ExpandsOn (T : Set A) (size count : A → K) (r c : K) : Prop := ∀ S ∈ T, size S ≤ r → c * size S ≤ count S

namespace ExpandsOn

theorem mono [IsOrderedRing K] (h : ExpandsOn T size count r c) (hsize : ∀ S ∈ T, 0 ≤ size S) (hr : r' ≤ r)
    (hc : c' ≤ c) : ExpandsOn T size count r' c' :=
  fun S hS hle => (mul_le_mul_of_nonneg_right hc (hsize S hS)).trans (h S hS (hle.trans hr))

theorem of_le (h : ExpandsOn T size count r c) (hcount : ∀ S ∈ T, count S ≤ count' S) : ExpandsOn T size count' r c :=
  fun S hS hle => (h S hS hle).trans (hcount S hS)

end ExpandsOn

end Paclib
