/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The definition and the lemmas marked "crypto-notes" are adapted from `Shared/ProofSystems/Derivation.lean` and
`Shared/ProofSystems/Derivation/Basic.lean` in note 000017 of https://github.com/anthropics/crypto-notes (commit a9d52cd),
which is dual licensed, MIT or CC0.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Derivations

A derivation is a list in which every entry follows from earlier ones. What "follows" means is a variable:
`Infers ps c` says that `c` follows from the list `ps`. An axiom follows from the empty list.

A proof is a derivation, and so is a circuit: a gate follows from the values that it reads. The definition is the one
that the crypto-notes library uses for its proof systems (resolution, cutting planes, Lovász–Schrijver, polynomial calculus,
resolution over parities and Frege systems). `Paclib.StraightLine` is another case of it
(`Paclib/Computability/Circuit/Derivation.lean`), and so are the Boolean circuits of that library
(`CaseStudies/CryptoNotes/Links.lean`).

## Main definitions

* `Paclib.IsDerivation Infers l`: `l`, newest entry first, is a derivation.
* `Paclib.Derivable Infers c`: some derivation contains `c`.

## Proved once

* `IsDerivation.induction_on`: what every inference preserves holds for every entry.
* `IsDerivation.map`, `IsDerivation.mono`: translations of derivations.
* `IsDerivation.append`: two derivations, one after the other.
* `IsDerivation.simulate`: if each inference can be imitated in `c` entries, a derivation can be imitated in `c` times
  as many.
* `isDerivation_reverse_ofFn_iff`: the same notion for a table `Fin s → α`.
-/

namespace Paclib

variable {α β : Type*} {R R' : List α → α → Prop} {S : List β → β → Prop} {l l' : List α} {a : α}

/-- A list, newest entry first, in which each entry is inferred from earlier ones. An entry can be used any number of
times. (crypto-notes: `ProofSystems.Derivation`.) -/
inductive IsDerivation (Infers : List α → α → Prop) : List α → Prop
  | nil : IsDerivation Infers []
  | cons {l ps : List α} {a : α} : IsDerivation Infers l → Infers ps a → ps ⊆ l → IsDerivation Infers (a :: l)

theorem isDerivation_cons : IsDerivation R (a :: l) ↔ IsDerivation R l ∧ ∃ ps, R ps a ∧ ps ⊆ l :=
  ⟨fun | .cons h hr hs => ⟨h, _, hr, hs⟩, fun ⟨h, _, hr, hs⟩ => h.cons hr hs⟩

namespace IsDerivation

/-- A property that every inference preserves holds for all entries. (crypto-notes) -/
theorem induction_on (h : IsDerivation R l) {P : α → Prop} (step : ∀ ps a, R ps a → (∀ p ∈ ps, P p) → P a) :
    ∀ a ∈ l, P a := by
  have h_of_mem_nil : ∀ a ∈ ([] : List α), P a := by
    simp
  have h_cons {l' ps : List α} {a : α} (hr : R ps a) (hs : ps ⊆ l') (ih : ∀ a ∈ l', P a) : ∀ b ∈ a :: l', P b :=
    List.forall_mem_cons.2 ⟨step _ _ hr fun p hp => ih p (hs hp), ih⟩
  show ∀ a ∈ l, P a
  induction h with
  | nil => exact h_of_mem_nil
  | cons _ hr hs ih => exact h_cons hr hs ih

/-- (crypto-notes) -/
theorem exists_premises (h : IsDerivation R l) : ∀ a ∈ l, ∃ ps, R ps a ∧ ps ⊆ l := by
  have h_exists_of_mem_nil : ∀ a ∈ ([] : List α), ∃ ps, R ps a ∧ ps ⊆ [] := by
    simp
  have h_cons {l' ps : List α} {a : α} (hr : R ps a) (hs : ps ⊆ l') (ih : ∀ a ∈ l', ∃ ps, R ps a ∧ ps ⊆ l') :
      ∀ b ∈ a :: l', ∃ ps, R ps b ∧ ps ⊆ a :: l' :=
    List.forall_mem_cons.2 ⟨⟨_, hr, List.subset_cons_of_subset _ hs⟩,
      fun a ha => (ih a ha).imp fun _ h => ⟨h.1, List.subset_cons_of_subset _ h.2⟩⟩
  show ∀ a ∈ l, ∃ ps, R ps a ∧ ps ⊆ l
  induction h with
  | nil => exact h_exists_of_mem_nil
  | cons _ hr hs ih => exact h_cons hr hs ih

/-- A translation of entries that respects inferences translates derivations. (crypto-notes) -/
theorem map (h : IsDerivation R l) (f : α → β) (hf : ∀ ps a, R ps a → ∃ qs, S qs (f a) ∧ qs ⊆ ps.map f) :
    IsDerivation S (l.map f) := by
  have h_isDerivation_map_cons {l' ps : List α} {a : α} (hr : R ps a) (hs : ps ⊆ l') (ih : IsDerivation S (l'.map f)) :
      IsDerivation S ((a :: l').map f) :=
    (hf _ _ hr).elim fun _ ⟨hq, hsub⟩ => ih.cons hq (List.Subset.trans hsub (List.map_subset f hs))
  show IsDerivation S (l.map f)
  induction h with
  | nil => exact nil
  | cons _ hr hs ih => exact h_isDerivation_map_cons hr hs ih

/-- Allowing more inferences. (crypto-notes) -/
theorem mono (h : IsDerivation R l) (hR : ∀ ps a, R ps a → R' ps a) : IsDerivation R' l := by
  simpa using h.map id fun ps a hr => ⟨ps, hR ps a hr, by simp⟩

/-- (crypto-notes) -/
theorem append (h : IsDerivation R l) (h' : IsDerivation R l') : IsDerivation R (l ++ l') := by
  have h_isDerivation_cons_append {m ps : List α} {a : α} (hr : R ps a) (hs : ps ⊆ m) (ih : IsDerivation R (m ++ l')) :
      IsDerivation R (a :: m ++ l') :=
    ih.cons hr (List.subset_append_of_subset_left _ hs)
  show IsDerivation R (l ++ l')
  induction h with
  | nil => exact h'
  | cons _ hr hs ih => exact h_isDerivation_cons_append hr hs ih

/-- If each inference can be imitated in at most `c` entries, then a derivation can be imitated in `c` times as many.
(crypto-notes) -/
theorem simulate (h : IsDerivation R l) (f : α → β) (c : ℕ)
    (step : ∀ ps a, R ps a → ∀ old, IsDerivation S old → (∀ p ∈ ps, f p ∈ old) →
      ∃ new, IsDerivation S new ∧ old ⊆ new ∧ f a ∈ new ∧ new.length ≤ old.length + c) :
    ∃ new, IsDerivation S new ∧ (∀ a ∈ l, f a ∈ new) ∧ new.length ≤ c * l.length := by
  have h_length_le_mul_length_cons {l' : List α} {a : α} {old new : List β} (hold : old.length ≤ c * l'.length)
      (hnew : new.length ≤ old.length + c) : new.length ≤ c * (a :: l').length := by
    rw [List.length_cons, Nat.mul_succ]
    omega
  have h_mem_of_subset_of_mem_of_mem {l' : List α} {a : α} {old new : List β} (hmem : ∀ x ∈ l', f x ∈ old) (hsub : old ⊆ new)
      (ha : f a ∈ new) : ∀ x ∈ a :: l', f x ∈ new :=
    List.forall_mem_cons.2 ⟨ha, fun x hx => hsub (hmem x hx)⟩
  have h_exists_isDerivation {l' ps : List α} {a : α} (hr : R ps a) (hs : ps ⊆ l') {old : List β} (hold : IsDerivation S old)
      (hmem : ∀ x ∈ l', f x ∈ old) (hlen : old.length ≤ c * l'.length) :
      ∃ new, IsDerivation S new ∧ (∀ x ∈ a :: l', f x ∈ new) ∧ new.length ≤ c * (a :: l').length :=
    (step _ _ hr old hold fun p hp => hmem p (hs hp)).imp fun _ ⟨hnew, hsub, ha, hlen'⟩ =>
      ⟨hnew, h_mem_of_subset_of_mem_of_mem hmem hsub ha, h_length_le_mul_length_cons hlen hlen'⟩
  have h_exists_nil : ∃ new, IsDerivation S new ∧ (∀ a ∈ ([] : List α), f a ∈ new) ∧ new.length ≤ c * ([] : List α).length :=
    ⟨[], nil, by simp, by simp⟩
  show ∃ new, IsDerivation S new ∧ (∀ a ∈ l, f a ∈ new) ∧ new.length ≤ c * l.length
  induction h with
  | nil => exact h_exists_nil
  | cons _ hr hs ih =>
    obtain ⟨_, hold, hmem, hlen⟩ := ih
    exact h_exists_isDerivation hr hs hold hmem hlen

end IsDerivation

/-- A table is a derivation when each value is inferred from values with smaller numbers. -/
theorem isDerivation_reverse_ofFn_iff {s : ℕ} {v : Fin s → α} :
    IsDerivation R (List.ofFn v).reverse ↔ ∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p := by
  have h_exists_lt_castSucc_iff {s : ℕ} (v : Fin (s + 1) → α) (i : Fin s) (p : α) :
      (∃ j < i, v j.castSucc = p) ↔ ∃ j < i.castSucc, v j = p := by
    simp only [Fin.exists_fin_succ', Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last i).not_gt, false_and, or_false]
  have h_mem_reverse_ofFn_iff {s : ℕ} (v : Fin (s + 1) → α) (p : α) :
      p ∈ (List.ofFn fun i => v i.castSucc).reverse ↔ ∃ j < Fin.last s, v j = p := by
    simp [Fin.exists_fin_succ', Fin.castSucc_lt_last]
  have h_isDerivation_reverse_ofFn_zero (v : Fin 0 → α) :
      IsDerivation R (List.ofFn v).reverse ↔ ∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p := by
    simpa using IsDerivation.nil
  have h_isDerivation_reverse_ofFn_iff (s : ℕ) (ih : ∀ {v : Fin s → α}, IsDerivation R (List.ofFn v).reverse ↔
      ∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p) (v : Fin (s + 1) → α) :
      IsDerivation R (List.ofFn v).reverse ↔ ∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p := by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
      isDerivation_cons, ih, Fin.forall_fin_succ']
    refine and_congr (forall_congr' fun i => exists_congr fun ps => and_congr .rfl <|
      forall₂_congr fun p _ => ?_) (exists_congr fun ps => and_congr .rfl <| forall₂_congr fun p _ => ?_)
    · exact h_exists_lt_castSucc_iff v i p
    · exact h_mem_reverse_ofFn_iff v p
  show IsDerivation R (List.ofFn v).reverse ↔ ∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p
  induction s with
  | zero => exact h_isDerivation_reverse_ofFn_zero v
  | succ s ih => exact h_isDerivation_reverse_ofFn_iff s ih v

/-- Every derivation of length `s` is a table of `s` values. -/
theorem exists_isDerivation_iff {s : ℕ} {P : List α → Prop} :
    (∃ l, IsDerivation R l ∧ l.length = s ∧ P l) ↔
      ∃ v : Fin s → α, (∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p) ∧ P (List.ofFn v).reverse := by
  have h_reverse_ofFn_get_reverse_cast (l : List α) :
      (List.ofFn fun i : Fin l.length => l.reverse.get (i.cast l.length_reverse.symm)).reverse = l := by
    rw [List.reverse_eq_iff]
    exact List.ext_get (by simp) (by simp)
  have h_mp : (∃ l, IsDerivation R l ∧ l.length = s ∧ P l) →
      ∃ v : Fin s → α, IsDerivation R (List.ofFn v).reverse ∧ P (List.ofFn v).reverse := by
    rintro ⟨l, h, rfl, hP⟩
    exact ⟨_, (h_reverse_ofFn_get_reverse_cast l).symm ▸ h, (h_reverse_ofFn_get_reverse_cast l).symm ▸ hP⟩
  have h_mpr : (∃ v : Fin s → α, IsDerivation R (List.ofFn v).reverse ∧ P (List.ofFn v).reverse) →
      ∃ l, IsDerivation R l ∧ l.length = s ∧ P l := by
    rintro ⟨v, h, hP⟩
    exact ⟨_, h, by simp, hP⟩
  show (∃ l, IsDerivation R l ∧ l.length = s ∧ P l) ↔
    ∃ v : Fin s → α, (∀ i, ∃ ps, R ps (v i) ∧ ∀ p ∈ ps, ∃ j < i, v j = p) ∧ P (List.ofFn v).reverse
  simp only [← isDerivation_reverse_ofFn_iff]
  constructor
  · exact h_mp
  · exact h_mpr

/-- `c` has a derivation, of any length. (crypto-notes) -/
def Derivable (R : List α → α → Prop) (a : α) : Prop := ∃ l, IsDerivation R l ∧ a ∈ l

namespace Derivable

/-- One derivation contains all the premises. (crypto-notes) -/
theorem exists_isDerivation_and_subset {ps : List α} (h : ∀ p ∈ ps, Derivable R p) : ∃ l, IsDerivation R l ∧ ps ⊆ l := by
  have h_cons_subset_append {p : α} {ps a b : List α} (hp : p ∈ a) (hps : ps ⊆ b) : p :: ps ⊆ a ++ b :=
    List.cons_subset.2 ⟨by simp [hp], List.subset_append_of_subset_right _ hps⟩
  have together_cons {p : α} {ps : List α} (hp : Derivable R p) (ih : ∃ l, IsDerivation R l ∧ ps ⊆ l) :
      ∃ l, IsDerivation R l ∧ p :: ps ⊆ l :=
    hp.elim fun a ⟨ha, hp⟩ => ih.elim fun b ⟨hb, hps⟩ => ⟨a ++ b, ha.append hb, h_cons_subset_append hp hps⟩
  have h_nil_subset_nil : ([] : List α) ⊆ [] := by
    simp
  have h_cons (p : α) (ps : List α) (ih : (∀ p ∈ ps, Derivable R p) → ∃ l, IsDerivation R l ∧ ps ⊆ l)
      (h : ∀ q ∈ p :: ps, Derivable R q) : ∃ l, IsDerivation R l ∧ p :: ps ⊆ l :=
    together_cons (List.forall_mem_cons.1 h).1 (ih (List.forall_mem_cons.1 h).2)
  show ∃ l, IsDerivation R l ∧ ps ⊆ l
  induction ps with
  | nil => exact ⟨[], .nil, h_nil_subset_nil⟩
  | cons p ps ih => exact h_cons p ps ih h

/-- (crypto-notes) -/
theorem infer {ps : List α} (hr : R ps a) (h : ∀ p ∈ ps, Derivable R p) : Derivable R a :=
  let ⟨l, hd, hs⟩ := exists_isDerivation_and_subset h
  ⟨a :: l, hd.cons hr hs, .head _⟩

/-- (crypto-notes) -/
theorem induction_on {P : α → Prop} (h : Derivable R a) (step : ∀ ps a, R ps a → (∀ p ∈ ps, P p) → P a) : P a :=
  let ⟨_, hd, ha⟩ := h
  hd.induction_on step a ha

end Derivable

end Paclib
