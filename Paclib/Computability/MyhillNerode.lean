/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Ching-Tsun Chou.
Copyright (c) 2026 Ching-Tsun Chou.
-/
import Paclib.Data.Set.Finite.Range
import Mathlib.Computability.MyhillNerode
import Mathlib.Computability.RegularExpressions
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Computability.MyhillNerode`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.
-/

namespace Paclib

/-- A language is regular if all its left quotients are in one finite set. -/
theorem Language.IsRegular.of_forall_leftQuotient_mem {α : Type*} {L : Language α} {s : Set (Language α)} (hs : s.Finite)
    (h : ∀ x, L.leftQuotient x ∈ s) : L.IsRegular :=
  .of_finite_range_leftQuotient (Set.Finite.range_of_forall_mem hs h)

/-- A finite language is regular. (CSLib: `IsRegular.zero`, `IsRegular.one` and `IsRegular.char` are cases) -/
theorem Set.Finite.isRegular {α : Type*} {L : Language α} (hL : Set.Finite L) : L.IsRegular := by
  have h_suffixes_finite : {y : List α | ∃ x ∈ L, y <:+ x}.Finite :=
    (hL.biUnion fun x _ => x.tails.finite_toSet).subset fun y ⟨x, hx, h⟩ => Set.mem_biUnion hx ((List.mem_tails y x).2 h)
  have h_range_subset : Set.range L.leftQuotient ⊆ 𝒫 {y : List α | ∃ x ∈ L, y <:+ x} := by
    rintro _ ⟨x, rfl⟩ y hy
    exact ⟨x ++ y, hy, List.suffix_append x y⟩
  show L.IsRegular
  exact .of_finite_range_leftQuotient (h_suffixes_finite.finite_subsets.subset h_range_subset)

/-- (CSLib: `IsRegular.top`) -/
theorem Language.isRegular_top {α : Type*} : (⊤ : Language α).IsRegular := by
  have h_leftQuotient (x : List α) : (⊤ : Language α).leftQuotient x = ⊤ := rfl
  show (⊤ : Language α).IsRegular
  exact Language.IsRegular.of_forall_leftQuotient_mem (Set.finite_singleton ⊤) h_leftQuotient

/-- (CSLib: `IsRegular.iSup`) -/
theorem Language.IsRegular.iSup {α : Type*} {ι : Sort*} [Finite ι] {L : ι → Language α} (h : ∀ i, (L i).IsRegular) :
    (⨆ i, L i).IsRegular := by
  have h_leftQuotient (x : List α) : (⨆ i, L i).leftQuotient x = ⨆ i, (L i).leftQuotient x :=
    _root_.Language.ext fun y => by simp only [Language.mem_leftQuotient, Language.mem_iSup]
  have h_finite (i : ι) : Finite (Set.range (L i).leftQuotient) := (h i).finite_range_leftQuotient.to_subtype
  show (⨆ i, L i).IsRegular
  exact Language.IsRegular.of_forall_leftQuotient_mem (Set.finite_range fun M : (i : ι) → Set.range (L i).leftQuotient => ⨆ i, (M i).1)
    fun x => ⟨fun i => ⟨(L i).leftQuotient x, x, rfl⟩, (h_leftQuotient x).symm⟩

/-- (CSLib: `IsRegular.iInf`) -/
theorem Language.IsRegular.iInf {α : Type*} {ι : Sort*} [Finite ι] {L : ι → Language α} (h : ∀ i, (L i).IsRegular) :
    (⨅ i, L i).IsRegular := by
  have h_compl : (⨅ i, L i)ᶜ = ⨆ i, (L i)ᶜ := compl_iInf
  show (⨅ i, L i).IsRegular
  exact .of_compl (h_compl ▸ Language.IsRegular.iSup fun i => (h i).compl)

/-- The preimage under a homomorphism. (CSLib: `IsRegular.preimage`) -/
theorem Language.IsRegular.preimage {α β : Type*} {L : Language β} (h : L.IsRegular) {f : List α → List β}
    (hf : ∀ x y, f (x ++ y) = f x ++ f y) : Language.IsRegular (f ⁻¹' L) := by
  have h_leftQuotient (x : List α) : Language.leftQuotient (f ⁻¹' L) x = f ⁻¹' L.leftQuotient (f x) :=
    Set.ext fun y => iff_of_eq (congrArg (· ∈ L) (hf x y))
  show Language.IsRegular (f ⁻¹' L)
  exact Language.IsRegular.of_forall_leftQuotient_mem (h.finite_range_leftQuotient.image fun M => f ⁻¹' M)
    fun x => ⟨_, ⟨f x, rfl⟩, (h_leftQuotient x).symm⟩

/-- Brzozowski's rule for a product. -/
theorem Language.leftQuotient_mul {α : Type*} (L M : Language α) (x : List α) :
    (L * M).leftQuotient x = L.leftQuotient x * M + sSup {N | ∃ u ∈ L, ∃ v, u ++ v = x ∧ M.leftQuotient v = N} := by
  have h_mp (y : List α) (h : x ++ y ∈ L * M) :
      (∃ v, x ++ v ∈ L ∧ ∃ w ∈ M, v ++ w = y) ∨ ∃ u ∈ L, ∃ v, u ++ v = x ∧ v ++ y ∈ M := by
    obtain ⟨u, hu, w, hw, h⟩ := h
    exact (List.append_eq_append_iff.1 h).symm.imp (fun ⟨v, hv, hy⟩ => ⟨v, hv ▸ hu, w, hw, hy.symm⟩)
      fun ⟨v, hv, hy⟩ => ⟨u, hu, v, hv.symm, hy ▸ hw⟩
  have h_mpr (y : List α) (h : (∃ v, x ++ v ∈ L ∧ ∃ w ∈ M, v ++ w = y) ∨ ∃ u ∈ L, ∃ v, u ++ v = x ∧ v ++ y ∈ M) :
      x ++ y ∈ L * M :=
    h.elim (fun ⟨v, hv, w, hw, h⟩ => ⟨x ++ v, hv, w, hw, h ▸ List.append_assoc x v w⟩)
      fun ⟨u, hu, v, h, hv⟩ => ⟨u, hu, v ++ y, hv, h ▸ (List.append_assoc u v y).symm⟩
  show (L * M).leftQuotient x = L.leftQuotient x * M + sSup {N | ∃ u ∈ L, ∃ v, u ++ v = x ∧ M.leftQuotient v = N}
  exact _root_.Language.ext fun y => .trans ⟨h_mp y, h_mpr y⟩ (or_congr .rfl
    ⟨fun ⟨u, hu, v, h, hy⟩ => ⟨_, ⟨u, hu, v, h, rfl⟩, hy⟩, fun ⟨_, ⟨u, hu, v, h, rfl⟩, hy⟩ => ⟨u, hu, v, h, hy⟩⟩)

/-- (CSLib: `IsRegular.mul`) -/
theorem Language.IsRegular.mul {α : Type*} {L M : Language α} (hL : L.IsRegular) (hM : M.IsRegular) : (L * M).IsRegular := by
  have h_finite := Set.Finite.image2 (fun N (s : Set (Language α)) => N * M + sSup s) hL.finite_range_leftQuotient
    hM.finite_range_leftQuotient.finite_subsets
  show (L * M).IsRegular
  exact Language.IsRegular.of_forall_leftQuotient_mem h_finite fun x => ⟨_, ⟨x, rfl⟩,
    {N | ∃ u ∈ L, ∃ v, u ++ v = x ∧ M.leftQuotient v = N}, fun _ ⟨_, _, v, _, h⟩ => ⟨v, h⟩, (Language.leftQuotient_mul L M x).symm⟩

open scoped Computability in
/-- Brzozowski's rule for the star, for a word that is not empty. -/
theorem Language.leftQuotient_kstar {α : Type*} (L : Language α) {x : List α} (hx : x ≠ []) :
    L∗.leftQuotient x = sSup {N | ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ L.leftQuotient v = N} * L∗ := by
  have h_append_mem {a u : List α} (ha : a ∈ L) (hu : u ∈ L∗) : a ++ u ∈ L∗ :=
    mul_kstar_le_kstar (a := L) (Language.append_mem_mul ha hu)
  have h_exists_append_nil (a y : List α) (ha : a ∈ L) (hy : ([] : List α) ++ y ∈ L∗) :
      ∃ u ∈ L∗, ∃ w, u ++ w = a ++ ([] : List α) ∧ y ∈ L.leftQuotient w * L∗ :=
    ⟨[], Language.nil_mem_kstar L, a, (List.append_nil a).symm, [], ((List.append_nil a).symm ▸ ha : a ++ [] ∈ L), y, hy, rfl⟩
  have h_exists_append_of_ne_nil (a v y : List α) (ha : a ∈ L) (ih : v ≠ [] → ∃ u ∈ L∗, ∃ w, u ++ w = v ∧ y ∈ L.leftQuotient w * L∗) (hv : v ≠ []) :
      ∃ u ∈ L∗, ∃ w, u ++ w = a ++ v ∧ y ∈ L.leftQuotient w * L∗ :=
    (ih hv).elim fun u ⟨hu, w, hw, hy⟩ =>
      ⟨a ++ u, h_append_mem ha hu, w, (List.append_assoc a u w).trans (congrArg (a ++ ·) hw), hy⟩
  have h_exists_append {a v y : List α} (ha : a ∈ L) (hy : v ++ y ∈ L∗)
      (ih : v ≠ [] → ∃ u ∈ L∗, ∃ w, u ++ w = v ∧ y ∈ L.leftQuotient w * L∗) :
      ∃ u ∈ L∗, ∃ w, u ++ w = a ++ v ∧ y ∈ L.leftQuotient w * L∗ := by
    rcases eq_or_ne v [] with rfl | hv
    · exact h_exists_append_nil a y ha hy
    · exact h_exists_append_of_ne_nil a v y ha ih hv
  have h_exists_nil : ∀ {x y : List α}, x ≠ [] → ([] : List (List α)).flatten = x ++ y → ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ y ∈ L.leftQuotient v * L∗ :=
    fun hx h => absurd (List.append_eq_nil_iff.1 h.symm).1 hx
  have h_exists_cons (a : List α) (s : List (List α))
      (ih : (∀ w ∈ s, w ∈ L) → ∀ {x y : List α}, x ≠ [] → s.flatten = x ++ y →
        ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ y ∈ L.leftQuotient v * L∗) (hs : ∀ w ∈ a :: s, w ∈ L) :
      ∀ {x y : List α}, x ≠ [] → (a :: s).flatten = x ++ y → ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ y ∈ L.leftQuotient v * L∗ :=
    fun {x y} hx h => (List.append_eq_append_iff.1 h).elim
      (fun ⟨v, hv, h'⟩ => hv ▸ h_exists_append (hs a List.mem_cons_self)
        (h' ▸ Language.join_mem_kstar fun w hw => hs w (List.mem_cons_of_mem a hw))
        fun hv' => ih (fun w hw => hs w (List.mem_cons_of_mem a hw)) hv' h')
      fun ⟨v, hv, h'⟩ => ⟨[], Language.nil_mem_kstar L, x, rfl, v, (hv ▸ hs a List.mem_cons_self : x ++ v ∈ L), s.flatten,
        Language.join_mem_kstar fun w hw => hs w (List.mem_cons_of_mem a hw), h'.symm⟩
  have h_exists (s : List (List α)) (hs : ∀ w ∈ s, w ∈ L) : ∀ {x y : List α}, x ≠ [] → s.flatten = x ++ y →
      ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ y ∈ L.leftQuotient v * L∗ := by
    induction s with
    | nil => exact h_exists_nil
    | cons a s ih => exact h_exists_cons a s ih hs
  have h_mp (y : List α) (h : x ++ y ∈ L∗) : y ∈ sSup {N | ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ L.leftQuotient v = N} * L∗ := by
    obtain ⟨s, h, hs⟩ := Language.mem_kstar.1 h
    obtain ⟨u, hu, v, hv, w, hw, z, hz, h⟩ := h_exists s hs hx h.symm
    exact ⟨w, ⟨_, ⟨u, hu, v, hv, rfl⟩, hw⟩, z, hz, h⟩
  have h_mpr (y : List α) (h : y ∈ sSup {N | ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ L.leftQuotient v = N} * L∗) : x ++ y ∈ L∗ := by
    obtain ⟨w, ⟨_, ⟨u, hu, v, rfl, rfl⟩, hw⟩, z, hz, rfl⟩ := h
    exact kstar_mul_kstar L ▸ (by simpa only [List.append_assoc] using Language.append_mem_mul hu (h_append_mem hw hz))
  show L∗.leftQuotient x = sSup {N | ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ L.leftQuotient v = N} * L∗
  exact _root_.Language.ext fun y => ⟨h_mp y, h_mpr y⟩

open scoped Computability in
/-- (CSLib: `IsRegular.kstar`) -/
theorem Language.IsRegular.kstar {α : Type*} {L : Language α} (hL : L.IsRegular) : L∗.IsRegular := by
  have h_finite := (hL.finite_range_leftQuotient.finite_subsets.image fun s => sSup s * L∗).insert L∗
  have h_mem (x : List α) : L∗.leftQuotient x ∈ insert L∗ ((fun s => sSup s * L∗) '' {s | s ⊆ Set.range L.leftQuotient}) :=
    (eq_or_ne x []).elim (fun h => .inl (h ▸ rfl)) fun h => .inr ⟨{N | ∃ u ∈ L∗, ∃ v, u ++ v = x ∧ L.leftQuotient v = N}, fun _ ⟨_, _, v, _, h⟩ => ⟨v, h⟩,
      (Language.leftQuotient_kstar L h).symm⟩
  show L∗.IsRegular
  exact Language.IsRegular.of_forall_leftQuotient_mem h_finite h_mem

/-- (CSLib: `IsRegular.regex`) -/
theorem RegularExpression.isRegular_matches' {α : Type*} (r : RegularExpression α) : r.matches'.IsRegular := by
  have h_epsilon : (RegularExpression.epsilon : RegularExpression α).matches'.IsRegular := Set.Finite.isRegular (Set.finite_singleton [])
  have h_char (a : α) : (RegularExpression.char a).matches'.IsRegular := Set.Finite.isRegular (Set.finite_singleton [a])
  show r.matches'.IsRegular
  induction r with
  | zero => exact Set.Finite.isRegular Set.finite_empty
  | epsilon => exact h_epsilon
  | char a => exact h_char a
  | plus _ _ hr hs => exact hr.add hs
  | comp _ _ hr hs => exact Language.IsRegular.mul hr hs
  | star _ hr => exact Language.IsRegular.kstar hr

/-- (CSLib: `IsRegular.of_finite_monoid`) -/
theorem Language.IsRegular.of_monoidHom {α M : Type*} [Monoid M] [Finite M] (f : FreeMonoid α →* M) (s : Set M) :
    Language.IsRegular {x | f (.ofList x) ∈ s} := by
  have h_leftQuotient (x : List α) :
      Language.leftQuotient {x | f (.ofList x) ∈ s} x = {y | f (.ofList x) * f (.ofList y) ∈ s} :=
    Set.ext fun y => iff_of_eq (congrArg (· ∈ s) (map_mul f (.ofList x) (.ofList y)))
  show Language.IsRegular {x | f (.ofList x) ∈ s}
  exact Language.IsRegular.of_forall_leftQuotient_mem (Set.finite_range fun m => ({y | m * f (.ofList y) ∈ s} : Language α))
    fun x => ⟨f (.ofList x), (h_leftQuotient x).symm⟩

/-- A language is regular when a homomorphism to a finite monoid recognizes it. (CSLib: `IsRegular.iff_finite_monoid`) -/
theorem Language.isRegular_iff_exists_monoidHom {α : Type*} {L : Language α} : L.IsRegular ↔
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (f : FreeMonoid α →* M) (s : Set M), L = {x | f (.ofList x) ∈ s} := by
  have h_unop_cons (σ : Type) (A : DFA α σ) (a : α) (x : List α)
      (ih : ∀ q, (FreeMonoid.lift (fun a => (.op fun q => A.step q a : (Function.End σ)ᵐᵒᵖ)) (.ofList x)).unop q = A.evalFrom q x) :
      ∀ q, (FreeMonoid.lift (fun a => (.op fun q => A.step q a : (Function.End σ)ᵐᵒᵖ)) (.ofList (a :: x))).unop q = A.evalFrom q (a :: x) :=
    fun q => (congrArg (fun m : (Function.End σ)ᵐᵒᵖ => m.unop q)
      (map_mul (FreeMonoid.lift _) (.of a) (.ofList x))).trans (ih (A.step q a))
  have h_unop {σ : Type} (A : DFA α σ) (x : List α) : ∀ q,
      (FreeMonoid.lift (fun a => (.op fun q => A.step q a : (Function.End σ)ᵐᵒᵖ)) (.ofList x)).unop q = A.evalFrom q x := by
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact h_unop_cons σ A a x ih
  have h_finite (σ : Type) [Finite σ] : Finite (Function.End σ)ᵐᵒᵖ := .of_equiv (σ → σ) MulOpposite.opEquiv
  have h_mp (h : L.IsRegular) :
      ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (f : FreeMonoid α →* M) (s : Set M), L = {x | f (.ofList x) ∈ s} := by
    obtain ⟨σ, _, A, rfl⟩ := h
    exact ⟨(Function.End σ)ᵐᵒᵖ, inferInstance, h_finite σ, FreeMonoid.lift fun a => .op fun q => A.step q a,
      {m | m.unop A.start ∈ A.accept}, _root_.Language.ext fun x => iff_of_eq (congrArg (· ∈ A.accept) (h_unop A x A.start).symm)⟩
  show L.IsRegular ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (f : FreeMonoid α →* M) (s : Set M), L = {x | f (.ofList x) ∈ s}
  exact ⟨h_mp, fun ⟨_, _, _, f, s, h⟩ => h ▸ Language.IsRegular.of_monoidHom f s⟩

end Paclib
