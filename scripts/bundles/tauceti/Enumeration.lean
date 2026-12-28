/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.
The theorems and their proofs are adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
`TauCeti/Computability/SacksSplitting/Basic.lean`, `Low.lean` and `Degree.lean`.
Copyright (c) 2026 The Tau Ceti contributors. Authors: The Tau Ceti contributors.
-/
import TauCeti.Computability.SacksSplitting.Degree

/-!
# Enumerations in finite stages as one structure

`TauCeti.IsNoncomputableEnumeration` is the bundle that comes third in Tau Ceti (docs/bundles.md): finite sets `B 0 ⊆ B 1 ⊆ …` that a program
can list, whose union is not computable. It extends `TauCeti.IsEnumeration`, which leaves the last condition out.

First come the links to sets: the unions of enumerations are exactly the computably enumerable (c.e.) sets. Then come the theorems that have
the bundle, stated with the structure.

This file is not part of paclib's build, because it imports Tau Ceti. docs/bundles.md says how to check it.
-/

open Filter TauCeti.Enumeration TauCeti.Priority TauCeti.SacksSplitting

namespace TauCeti

/-- `B` is a **computable enumeration in finite stages**: `B 0 ⊆ B 1 ⊆ …` are finite sets, and a program lists them. -/
structure IsEnumeration (B : ℕ → Finset ℕ) : Prop where
  monotone : Monotone B
  computable : Computable fun s => Finset.equivBitIndices.symm (B s)

/-- An enumeration in finite stages of a set that is not computable. -/
structure IsNoncomputableEnumeration (B : ℕ → Finset ℕ) : Prop extends IsEnumeration B where
  not_computable : ¬ComputablePred (· ∈ stageLimit B)

variable {A : Set ℕ} {B C : ℕ → Finset ℕ}

/-! ## The link to sets -/

theorem IsEnumeration.rePred (hB : IsEnumeration B) : REPred (· ∈ stageLimit B) :=
  rePred_mem_stageLimit (computablePred_mem_of_computable_equivBitIndices hB.computable)

/-- The c.e. sets are the sets that have an enumeration. -/
theorem rePred_iff_exists_isEnumeration : REPred (· ∈ A) ↔ ∃ B, IsEnumeration B ∧ stageLimit B = A := by
  constructor
  · intro hA
    obtain ⟨B, hm, -, hc, hlim⟩ := rePred_iff_exists_stages.1 hA
    exact ⟨B, ⟨hm, hc⟩, hlim⟩
  · rintro ⟨B, hB, rfl⟩
    exact hB.rePred

/-- The c.e. sets that are not computable are the sets that have a noncomputable enumeration. -/
theorem rePred_and_not_computablePred_iff :
    REPred (· ∈ A) ∧ ¬ComputablePred (· ∈ A) ↔ ∃ B, IsNoncomputableEnumeration B ∧ stageLimit B = A := by
  constructor
  · rintro ⟨hA, hnc⟩
    obtain ⟨B, hB, rfl⟩ := rePred_iff_exists_isEnumeration.1 hA
    exact ⟨B, ⟨hB, hnc⟩, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨hB.rePred, hB.not_computable⟩

namespace IsNoncomputableEnumeration

/-! ## Splitting a set against a target `C` -/

theorem finite_injurySet (hC : IsNoncomputableEnumeration C) (hB : Computable fun s => Finset.equivBitIndices.symm (B s)) (k : ℕ) :
    (injurySet (halfStage B C k.bodd) (restraint B C) k).Finite :=
  SacksSplitting.finite_injurySet hB hC.monotone hC.computable hC.not_computable k

theorem exists_eventually_agreementLength_eq_and_agreementRestraint_eq (hC : IsNoncomputableEnumeration C)
    (hB : Computable fun s => Finset.equivBitIndices.symm (B s)) (k : ℕ) :
    ∃ n b, ∀ᶠ s in atTop, agreementLength C (stage B C s) s k = n ∧ agreementRestraint C (stage B C s) s k = b :=
  SacksSplitting.exists_eventually_agreementLength_eq_and_agreementRestraint_eq hB hC.monotone hC.computable hC.not_computable k

theorem eval_ne_oracle (hC : IsNoncomputableEnumeration C) (hB : Computable fun s => Finset.equivBitIndices.symm (B s)) (e : ℕ)
    (b : Bool) :
    Oracle.Single.Code.eval (splitHalf B C b).oracle (Denumerable.ofNat Oracle.Single.Code e) ≠ (stageLimit C).oracle :=
  SacksSplitting.eval_ne_oracle hB hC.monotone hC.computable hC.not_computable e b

/-- Neither half computes the target. -/
theorem not_turingReducible_splitHalf (hC : IsNoncomputableEnumeration C)
    (hB : Computable fun s => Finset.equivBitIndices.symm (B s)) (b : Bool) :
    ¬TuringReducible (stageLimit C).oracle (splitHalf B C b).oracle :=
  SacksSplitting.not_turingReducible_splitHalf hB hC.monotone hC.computable hC.not_computable b

/-- Both halves are low. -/
theorem low_splitHalf (hC : IsNoncomputableEnumeration C) (hB : Computable fun s => Finset.equivBitIndices.symm (B s)) (b : Bool) :
    (splitHalf B C b).Low :=
  SacksSplitting.low_splitHalf hB hC.monotone hC.computable hC.not_computable b

/-! ## Splitting a set against itself -/

/-- Neither half computes the other. -/
theorem not_turingReducible_splitHalf_self (hB : IsNoncomputableEnumeration B) (b : Bool) :
    ¬TuringReducible (splitHalf B B b).oracle (splitHalf B B (!b)).oracle := by
  intro h
  have hjoin : TuringReducible ((splitHalf B B false).join (splitHalf B B true)).oracle (splitHalf B B (!b)).oracle := by
    cases b
    · exact Set.join_turingReducible h .rfl
    · exact Set.join_turingReducible .rfl h
  have hle := (turingEquivalent_stageLimit_join_splitHalf hB.computable hB.computable).1.trans hjoin
  exact hB.not_turingReducible_splitHalf hB.computable (!b) hle

theorem incompRel_splitHalf_self (hB : IsNoncomputableEnumeration B) :
    IncompRel TuringReducible (splitHalf B B false).oracle (splitHalf B B true).oracle :=
  ⟨hB.not_turingReducible_splitHalf_self false, hB.not_turingReducible_splitHalf_self true⟩

theorem not_computablePred_mem_splitHalf_self (hB : IsNoncomputableEnumeration B) (b : Bool) :
    ¬ComputablePred (· ∈ splitHalf B B b) := by
  intro h
  exact hB.not_turingReducible_splitHalf_self b (((Set.turingReducible_empty_iff _).2 h).trans (Set.empty_turingReducible _))

/-- Each half has a degree strictly between `0` and the degree of the set. -/
theorem degree_splitHalf_self_mem_Ioo (hB : IsNoncomputableEnumeration B) (b : Bool) :
    toAntisymmetrization TuringReducible (splitHalf B B b).oracle ∈
      Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
        (toAntisymmetrization TuringReducible (stageLimit B).oracle) := by
  simp only [Set.mem_Ioo, lt_iff_le_not_ge, turingDegree_le_iff]
  have hlow : ¬TuringReducible (splitHalf B B b).oracle (∅ : Set ℕ).oracle := fun h =>
    hB.not_computablePred_mem_splitHalf_self b ((Set.turingReducible_empty_iff _).1 h)
  have hle := turingReducible_splitHalf_stageLimit hB.computable hB.computable b
  exact ⟨⟨Set.empty_turingReducible _, hlow⟩, hle, hB.not_turingReducible_splitHalf hB.computable b⟩

end IsNoncomputableEnumeration

/-! ## The originals, with their statements unchanged -/

section Originals

variable (hB : Computable fun s => Finset.equivBitIndices.symm (B s)) (hCm : Monotone C)
  (hC : Computable fun s => Finset.equivBitIndices.symm (C s)) (hnc : ¬ComputablePred (· ∈ stageLimit C))
include hCm hC hnc

example (b : Bool) : ¬TuringReducible (splitHalf C C b).oracle (splitHalf C C (!b)).oracle :=
  IsNoncomputableEnumeration.not_turingReducible_splitHalf_self ⟨⟨hCm, hC⟩, hnc⟩ b

example : IncompRel TuringReducible (splitHalf C C false).oracle (splitHalf C C true).oracle :=
  IsNoncomputableEnumeration.incompRel_splitHalf_self ⟨⟨hCm, hC⟩, hnc⟩

example (b : Bool) : ¬ComputablePred (· ∈ splitHalf C C b) :=
  IsNoncomputableEnumeration.not_computablePred_mem_splitHalf_self ⟨⟨hCm, hC⟩, hnc⟩ b

example (b : Bool) : toAntisymmetrization TuringReducible (splitHalf C C b).oracle ∈
    Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
      (toAntisymmetrization TuringReducible (stageLimit C).oracle) :=
  IsNoncomputableEnumeration.degree_splitHalf_self_mem_Ioo ⟨⟨hCm, hC⟩, hnc⟩ b

end Originals
end TauCeti
