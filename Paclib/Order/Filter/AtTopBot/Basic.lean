/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/leanprover/cslib (v4.36.0, commit 22b3963), Apache 2.0:
Copyright (c) 2025 Ching-Tsun Chou.

Adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b), Apache 2.0:
Copyright (c) 2026 The Tau Ceti contributors.
-/
import Paclib.Data.Nat.SuccPred
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.Order.Filter.AtTopBot.Basic`

## From CSLib

The lemmas marked "CSLib" are adapted from CSLib, which is under the Apache 2.0 licence, as paclib is.
`docs/cslib-formal-conjectures.md` says how they were chosen.

## From Tau Ceti

The lemmas marked "Tau Ceti" are adapted from Tau Ceti, which is under the Apache 2.0 licence, as paclib is.
`docs/tau-ceti-abc-lean.md` says how they were chosen.
-/

namespace Paclib

open _root_.Filter in
/-- (CSLib: `frequently_iff_strictMono`) -/
theorem Filter.frequently_atTop_iff_exists_strictMono {p : ℕ → Prop} :
    (∃ᶠ n in atTop, p n) ↔ ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, p (f n) :=
  ⟨extraction_of_frequently_atTop, fun ⟨_, hf, hp⟩ => hf.tendsto_atTop.frequently (Frequently.of_forall hp)⟩

open _root_.Filter in
/-- A diagonal argument: if `P k` holds eventually for each `k`, then `P (κ n)` holds eventually for some `κ` that tends to infinity.
(Tau Ceti: `exists_tendsto_atTop_of_forall_eventually`) -/
theorem Filter.exists_tendsto_atTop_eventually {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, P (κ n) n := by
  classical
  have h_eventually_le (N : ℕ → ℕ) (k : ℕ) : ∀ᶠ (a : ℕ) in atTop, k ≤ Nat.findGreatest (fun k => ∀ j ≤ k, N j ≤ a) a := by
    filter_upwards [eventually_ge_atTop k, (eventually_all_finset (Finset.range (k + 1))).2
      fun j _ => eventually_ge_atTop (N j)] with n hkn hn
    exact Nat.le_findGreatest hkn fun j hj => hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have h_eventually_findGreatest (N : ℕ → ℕ) (hN : ∀ (k b : ℕ), N k ≤ b → P k b) :
      ∀ᶠ (n : ℕ) in atTop, P ((fun n => Nat.findGreatest (fun k => ∀ j ≤ k, N j ≤ n) n) n) n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    refine hN _ _ (Nat.findGreatest_spec (P := fun k => ∀ j ≤ k, N j ≤ n) (Nat.zero_le n)
      (fun j hj => ?_) _ le_rfl)
    rwa [Nat.le_zero.1 hj]
  have h_exists_tendsto (N : ℕ → ℕ) (hN : ∀ (k b : ℕ), N k ≤ b → P k b) : ∃ κ, Tendsto κ atTop atTop ∧ ∀ᶠ (n : ℕ) in atTop, P (κ n) n := by
    refine ⟨fun n => Nat.findGreatest (fun k => ∀ j ≤ k, N j ≤ n) n, tendsto_atTop.2 fun k => ?_, ?_⟩
    · exact h_eventually_le N k
    · exact h_eventually_findGreatest N hN
  show ∃ κ, Tendsto κ atTop atTop ∧ ∀ᶠ (n : ℕ) in atTop, P (κ n) n
  choose N hN using fun k => eventually_atTop.1 (h k)
  exact h_exists_tendsto N hN

open _root_.Filter in
/-- (Tau Ceti: `tendsto_comp_natFloor_iff`) -/
theorem Filter.tendsto_comp_natFloor_iff {R X : Type*} [Semiring R] [LinearOrder R]
    [FloorSemiring R] {u : ℕ → X} {l : Filter X} :
    Tendsto (fun x : R => u ⌊x⌋₊) atTop l ↔ Tendsto u atTop l := by
  have hcast : Tendsto (fun n : ℕ => (n : R)) atTop atTop :=
    tendsto_atTop_atTop.2 fun x =>
      ⟨⌈x⌉₊, fun n hn => Nat.le_of_ceil_le hn⟩
  have h_tendsto_atTop (h : Tendsto (fun (x : R) => u ⌊x⌋₊) atTop l) : Tendsto u atTop l := by
    simpa [Function.comp_def] using h.comp hcast
  have h_exists_forall_le_imp_le_floor : ∀ (b : ℕ), ∃ i, ∀ (a : R), i ≤ a → b ≤ ⌊a⌋₊ := fun n => ⟨n, fun x hx => Nat.le_floor hx⟩
  show Tendsto (fun (x : R) => u ⌊x⌋₊) atTop l ↔ Tendsto u atTop l
  refine ⟨fun h => ?_, fun h => h.comp ?_⟩
  · exact h_tendsto_atTop h
  · exact tendsto_atTop_atTop.2 h_exists_forall_le_imp_le_floor

open _root_.Filter in
/-- A sequence that tends to infinity with steps up of at most one takes every large value.
(Tau Ceti: `map_atTop_eq_of_le_add_one`) -/
theorem Filter.map_atTop_eq_of_le_add_one {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (hle : ∀ᶠ n in atTop, g (n + 1) ≤ g n + 1) : map g atTop = atTop := by
  have h_image_mem (s : Set ℕ) (K : ℕ) (hK : ∀ (b : ℕ), K ≤ b → b ∈ s ∧ g (b + 1) ≤ g b + 1) : g '' s ∈ atTop := by
    suffices h : ∀ m, g K ≤ m → ∃ n, K ≤ n ∧ g n = m from mem_atTop_sets.2 ⟨g K, fun m hm => by
      obtain ⟨n, hn, rfl⟩ := h m hm
      exact ⟨n, (hK n hn).1, rfl⟩⟩
    intro m hm
    obtain ⟨A, hA⟩ := (hg.eventually_ge_atTop m).exists_forall_of_atTop
    obtain ⟨n, hn, hgn⟩ := Paclib.Nat.exists_mem_Icc_eq (le_max_left K A) (fun i hKi _ => (hK i hKi).2) hm
      (hA (max K A) (le_max_right K A))
    exact ⟨n, hn.1, hgn⟩
  show map g atTop = atTop
  refine le_antisymm hg (le_map fun s hs => ?_)
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((eventually_mem_set.2 hs).and hle)
  exact h_image_mem s K hK

open _root_.Filter in
/-- (Tau Ceti: `tendsto_comp_iff_of_le_add_one`) -/
theorem Filter.tendsto_comp_iff_of_le_add_one {X : Type*} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (hle : ∀ᶠ n in atTop, g (n + 1) ≤ g n + 1) {u : ℕ → X} {l : Filter X} :
    Tendsto (u ∘ g) atTop l ↔ Tendsto u atTop l := by
  rw [← tendsto_map'_iff, Filter.map_atTop_eq_of_le_add_one hg hle]

end Paclib
