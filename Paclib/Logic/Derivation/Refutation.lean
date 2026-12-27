/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Paclib.Logic.Derivation.Basic

/-!
# Derivations of a given entry

A refutation in a proof system is a derivation that contains the contradiction, and a proof of `A` is one that contains
`A`. What differs from one proof system to another is the rule and the contradiction, so here both are variables.

`generalize_decl` wrote this definition from the refutations of resolution, resolution over parities, cutting planes, semantic
cutting planes and Lovász–Schrijver in the crypto-notes library. The links are in
`CaseStudies/CryptoNotes/Families.lean`.

## Main definitions

* `Paclib.IsDerivationOf R l a`: `l` is a derivation, and `a` is one of its entries.

## Proved once

* `IsDerivationOf.induction_on`: soundness. What every inference preserves holds for `a`.
* `IsDerivationOf.mono`, `IsDerivationOf.map`: more rules, and translations.
* `IsDerivationOf.simulate`: if each inference of one system can be imitated in `c` entries of another, a derivation of `a`
  can be imitated in `c` times as many.
-/

namespace Paclib

variable {α β : Type*} {R R' : List α → α → Prop} {S : List β → β → Prop} {l : List α} {a : α}

/-- `l` is a derivation, newest entry first, and `a` is one of its entries. -/
def IsDerivationOf (R : List α → α → Prop) (l : List α) (a : α) : Prop := IsDerivation R l ∧ a ∈ l

-- `Derivable` says that there is one
example : Derivable R a ↔ ∃ l, IsDerivationOf R l a := .rfl

namespace IsDerivationOf

theorem derivable (h : IsDerivationOf R l a) : Derivable R a := ⟨l, h⟩

/-- Soundness: a property that every inference preserves holds for what is derived. -/
theorem induction_on (h : IsDerivationOf R l a) {P : α → Prop} (step : ∀ ps a, R ps a → (∀ p ∈ ps, P p) → P a) : P a :=
  h.1.induction_on step a h.2

/-- Allowing more inferences. -/
theorem mono (h : IsDerivationOf R l a) (hR : ∀ ps a, R ps a → R' ps a) : IsDerivationOf R' l a :=
  ⟨h.1.mono hR, h.2⟩

/-- A translation of entries that respects inferences translates derivations. -/
theorem map (h : IsDerivationOf R l a) (f : α → β) (hf : ∀ ps a, R ps a → ∃ qs, S qs (f a) ∧ qs ⊆ ps.map f) :
    IsDerivationOf S (l.map f) (f a) :=
  ⟨h.1.map f hf, List.mem_map_of_mem h.2⟩

/-- If each inference can be imitated in at most `c` entries, then a derivation of `a` can be imitated in `c` times as
many. -/
theorem simulate (h : IsDerivationOf R l a) (f : α → β) (c : ℕ)
    (step : ∀ ps a, R ps a → ∀ old, IsDerivation S old → (∀ p ∈ ps, f p ∈ old) →
      ∃ new, IsDerivation S new ∧ old ⊆ new ∧ f a ∈ new ∧ new.length ≤ old.length + c) :
    ∃ new, IsDerivationOf S new (f a) ∧ new.length ≤ c * l.length :=
  let ⟨new, hd, hmem, hlen⟩ := h.1.simulate f c step
  ⟨new, ⟨hd, hmem a h.2⟩, hlen⟩

end IsDerivationOf

end Paclib
