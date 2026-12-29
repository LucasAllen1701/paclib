/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

Adapted from https://github.com/AxiomMath/CFSG (commit a41915e), Apache 2.0.
-/
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-!
# Basic lemmas at the place of `Mathlib.GroupTheory.Sylow`

## From CFSG

The lemmas marked "CFSG" are adapted from AxiomMath's formalization of the classification of finite simple groups, which is under the
Apache 2.0 licence, as paclib is. `docs/cfsg.md` says how they were chosen.
-/

namespace Paclib

variable {G N : Type*} [Group G] [MulOneClass N]

/-- A normal Sylow subgroup contains every `p`-subgroup. -/
theorem Sylow.le_of_isPGroup {p : ℕ} (P : Sylow p G) [(P : Subgroup G).Normal] {Q : Subgroup G} (hQ : IsPGroup p Q) : Q ≤ P := by
  have h_sup : Q ⊔ P = P := (P.maximal_isPGroup.eq_of_ge (hQ.to_sup_of_normal_right P.isPGroup) le_sup_right)
  show Q ≤ P
  exact sup_eq_right.1 h_sup

/-- A normal Sylow subgroup consists of the elements whose order is a power of `p`. (CFSG:
`GroupTheory.mem_sylow_of_pow_eq_one`, one direction, for a finite group) -/
theorem Sylow.mem_iff_exists_pow_eq_one {p : ℕ} (P : Sylow p G) [(P : Subgroup G).Normal] {x : G} :
    x ∈ P ↔ ∃ k : ℕ, x ^ p ^ k = 1 := by
  have h_exists (hx : x ∈ P) : ∃ k : ℕ, x ^ p ^ k = 1 := by simpa [Subtype.ext_iff] using P.isPGroup ⟨x, hx⟩
  have h_isPGroup (k : ℕ) (hk : x ^ p ^ k = 1) : IsPGroup p (Subgroup.zpowers x) :=
    .of_card_dvd_pow ((Nat.card_zpowers x).symm ▸ orderOf_dvd_of_pow_eq_one hk)
  have h_mem : (∃ k : ℕ, x ^ p ^ k = 1) → x ∈ P := by
    rintro ⟨k, hk⟩
    exact Sylow.le_of_isPGroup P (h_isPGroup k hk) (_root_.Subgroup.mem_zpowers x)
  show x ∈ P ↔ ∃ k : ℕ, x ^ p ^ k = 1
  exact ⟨h_exists, h_mem⟩

/-- If a Sylow subgroup is normal, then elements whose orders are powers of `p` generate a `p`-group. -/
theorem Sylow.isPGroup_closure_iff {p : ℕ} (P : Sylow p G) [(P : Subgroup G).Normal] {S : Set G} :
    IsPGroup p (Subgroup.closure S) ↔ ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1 := by
  have h_iff : IsPGroup p (Subgroup.closure S) ↔ Subgroup.closure S ≤ P := ⟨Sylow.le_of_isPGroup P, P.isPGroup.to_le⟩
  show IsPGroup p (Subgroup.closure S) ↔ ∀ s ∈ S, ∃ k : ℕ, s ^ p ^ k = 1
  rw [h_iff, _root_.Subgroup.closure_le]
  exact forall₂_congr fun s _ => Sylow.mem_iff_exists_pow_eq_one P

open scoped _root_.Pointwise in
/-- Each `p`-subgroup has a conjugate in `U`, if the index of `U` is not divisible by `p`. -/
theorem IsPGroup.exists_conj_smul_le_of_not_dvd_index {p : ℕ} [Fact p.Prime] {Q U : Subgroup G} (hQ : IsPGroup p Q) (hU : ¬ p ∣ U.index) :
    ∃ g : G, MulAut.conj g • Q ≤ U := by
  have h_nonempty : (MulAction.fixedPoints Q (G ⧸ U)).Nonempty := hQ.nonempty_fixed_point_of_prime_not_dvd_card _ hU
  have h_mem (g : G) (hg : (g : G ⧸ U) ∈ MulAction.fixedPoints Q (G ⧸ U)) (q : G) (hq : q ∈ Q) : g⁻¹ * q * g ∈ U := by
    simpa [mul_assoc] using U.inv_mem (QuotientGroup.eq.1 (hg ⟨q, hq⟩))
  have h_le (g : G) (hg : (g : G ⧸ U) ∈ MulAction.fixedPoints Q (G ⧸ U)) : MulAut.conj g⁻¹ • Q ≤ U := by
    rintro _ ⟨q, hq, rfl⟩
    simpa using h_mem g hg q hq
  show ∃ g : G, MulAut.conj g • Q ≤ U
  obtain ⟨⟨g⟩, hg⟩ := h_nonempty
  exact ⟨g⁻¹, h_le g hg⟩

open scoped _root_.Pointwise in
/-- A subgroup whose index is not divisible by `p` contains a Sylow subgroup. (CFSG:
`GroupTheory.exists_isPGroup_not_dvd_index_map_le`, for the preimage of a subgroup in a finite group) -/
theorem Sylow.exists_le_of_not_dvd_index {p : ℕ} [Fact p.Prime] {U : Subgroup G} (hU : ¬ p ∣ U.index) :
    ∃ P : Sylow p G, (P : Subgroup G) ≤ U := by
  let P : Sylow p G := default
  have h_exists : ∃ g : G, MulAut.conj g • (P : Subgroup G) ≤ U := IsPGroup.exists_conj_smul_le_of_not_dvd_index P.isPGroup hU
  show ∃ P : Sylow p G, (P : Subgroup G) ≤ U
  obtain ⟨g, hg⟩ := h_exists
  exact ⟨g • P, hg⟩

/-- If the kernel is a `p`-group and meets one Sylow subgroup trivially, then the map is injective. (CFSG:
`injective_of_isPGroup_ker_of_sylow`) -/
theorem Sylow.injective_of_disjoint_ker {p : ℕ} (P : Sylow p G) {f : G →* N} (hf : IsPGroup p f.ker)
    (h : Disjoint (P : Subgroup G) f.ker) : Function.Injective f :=
  (MonoidHom.ker_eq_bot_iff f).1 (h.eq_bot_of_ge (hf.le_sylow_of_normal P))

end Paclib
