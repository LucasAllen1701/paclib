/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
-/
import Mathlib.Computability.Reduce

/-!
# Reductions by any kind of function

Many-one reductions come in several kinds, which differ only in the functions that they allow: computable ones, computable
and injective ones, or polynomial-time ones. Here that kind of function is a variable.

It covers decidable problems too. To decide `p` is to reduce it to `fun b => b = true`, and the kind of function says whether
it is decided by a computable function, a primitive recursive one or one in polynomial time.

`generalize_decl` wrote this definition from the two reductions of the crypto-notes library, and found `ReducibleBy.not` there.
The link to the decidable problems was found by hand. The links to the library are in `scripts/corpora/CryptoLinks.lean`.

## Main definitions

* `Paclib.ReducibleBy C p q`: some function `f` of the kind `C` has `p a ↔ q (f a)` for all `a`.

## Links to Mathlib

* `manyOneReducible_iff`, `oneOneReducible_iff`
* `computablePred_iff_reducibleBy`, `primrecPred_iff_reducibleBy`

## Proved once

* `ReducibleBy.trans`: composition. With `q` decidable it says that `p` is decidable too.
* `ReducibleBy.not`: the same function reduces the complements.
* `reducibleBy_eq_true_iff`: deciding, written with `decide`.
-/

namespace Paclib

variable {α β γ : Type*} {C C' : (α → β) → Prop} {D : (β → γ) → Prop} {E : (α → γ) → Prop}
  {p : α → Prop} {q : β → Prop} {r : γ → Prop}

/-- `p` reduces to `q` by a function of the kind `C`. -/
def ReducibleBy (C : (α → β) → Prop) (p : α → Prop) (q : β → Prop) : Prop := ∃ f, C f ∧ ∀ a, p a ↔ q (f a)

namespace ReducibleBy

theorem refl {C : (α → α) → Prop} (hC : C id) (p : α → Prop) : ReducibleBy C p p := ⟨id, hC, fun _ => .rfl⟩

/-- Reductions compose, if the functions do. -/
theorem trans (h : ReducibleBy C p q) (h' : ReducibleBy D q r) (comp : ∀ f g, C f → D g → E (g ∘ f)) :
    ReducibleBy E p r :=
  let ⟨f, hf, hpq⟩ := h
  let ⟨g, hg, hqr⟩ := h'
  ⟨g ∘ f, comp f g hf hg, fun a => (hpq a).trans (hqr (f a))⟩

/-- The same function reduces the complements. -/
theorem not (h : ReducibleBy C p q) : ReducibleBy C (fun a => ¬p a) fun b => ¬q b :=
  h.imp fun _ hf => ⟨hf.1, fun a => not_congr (hf.2 a)⟩

/-- Allowing more functions. -/
theorem imp (h : ReducibleBy C p q) (hC : ∀ f, C f → C' f) : ReducibleBy C' p q :=
  Exists.imp (fun f hf => ⟨hC f hf.1, hf.2⟩) h

end ReducibleBy

/-- To decide `p` is to reduce it to `fun b => b = true`. -/
theorem reducibleBy_eq_true_iff {C : (α → Bool) → Prop} [DecidablePred p] :
    ReducibleBy C p (· = true) ↔ C fun a => decide (p a) := by
  have eq_decide : ∀ f : α → Bool, (∀ a, p a ↔ f a = true) → f = fun a => decide (p a) := fun f h =>
    funext fun a => by simp [h]
  have mp : ReducibleBy C p (· = true) → C fun a => decide (p a) := fun ⟨f, hf, h⟩ => eq_decide f h ▸ hf
  show ReducibleBy C p (· = true) ↔ C fun a => decide (p a)
  exact ⟨mp, fun h => ⟨_, h, by simp⟩⟩

section Links

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] {p : α → Prop} {q : β → Prop} {r : γ → Prop}

theorem manyOneReducible_iff : p ≤₀ q ↔ ReducibleBy Computable p q := .rfl

theorem oneOneReducible_iff : p ≤₁ q ↔ ReducibleBy (fun f => Computable f ∧ f.Injective) p q :=
  exists_congr fun _ => and_assoc.symm

theorem computablePred_iff_reducibleBy : ComputablePred p ↔ ReducibleBy Computable p (· = true) := by
  classical exact computablePred_iff_computable_decide.trans reducibleBy_eq_true_iff.symm

theorem primrecPred_iff_reducibleBy : PrimrecPred p ↔ ReducibleBy Primrec p (· = true) := by
  classical exact primrecPred_iff_primrec_decide.trans reducibleBy_eq_true_iff.symm

-- Mathlib proves these three one by one; here each is `ReducibleBy.trans`
example (h : p ≤₀ q) (h' : q ≤₀ r) : p ≤₀ r := ReducibleBy.trans h h' fun _ _ hf hg => hg.comp hf

example (h : p ≤₁ q) (h' : q ≤₁ r) : p ≤₁ r :=
  oneOneReducible_iff.2 <| (oneOneReducible_iff.1 h).trans (oneOneReducible_iff.1 h') fun _ _ hf hg =>
    ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

example (h : p ≤₀ q) (h' : ComputablePred q) : ComputablePred p :=
  computablePred_iff_reducibleBy.2 <| ReducibleBy.trans h (computablePred_iff_reducibleBy.1 h') fun _ _ hf hg => hg.comp hf

end Links

end Paclib
