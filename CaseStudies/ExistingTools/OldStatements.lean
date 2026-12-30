/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The statements are those of lemmas that paclib adapted from https://github.com/TauCetiProject/TauCeti (v4.36.0, commit d91980b),
https://github.com/lsernau/abc-lean (commit 6b1a33c), https://github.com/anthropics/formal-math (commit 6bb031d),
https://github.com/openai/math (commit 25d68c0) and https://github.com/constantterm/gln (commit 9924a35), all Apache 2.0, and
https://github.com/anthropics/crypto-notes (commit a9d52cd), MIT or CC0.
-/
import Mathlib
import Paclib.Algebra.BigOperators.Finsupp.Basic
import Paclib.Analysis.Convex.Function
import Paclib.Data.Fintype.Card
import Paclib.GroupTheory.ClassEquation
import Paclib.GroupTheory.GroupAction.Primitive
import Paclib.GroupTheory.GroupExtension.Basic
import Paclib.GroupTheory.IsSubnormal
import Paclib.GroupTheory.Nilpotent
import Paclib.GroupTheory.Sylow
import Paclib.LinearAlgebra.Dimension.Finrank
import Paclib.LinearAlgebra.Matrix.NonsingularInverse
import Paclib.LinearAlgebra.Matrix.Polynomial
import Paclib.LinearAlgebra.Span.Basic
import Paclib.Logic.Relation.Square
import Paclib.NumberTheory.ZetaValues
import Paclib.Order.Atoms.Finite

/-!
# The statements that paclib had before 2026-12-29, from the general forms that replaced them

On 2026-12-29 the generalizer, the antiunifier, the bundle search and `#family` ran on all of paclib (`docs/existing-tools.md`). Each old
statement follows from its new form, or from one theorem of Mathlib or Lean.
-/

namespace Paclib

open Filter _root_.Relation

/-! ## Any finite set instead of all of a finite type -/

/-- `Finset.card_filter_le_card_filter_of_le` -/
example {α ι : Type*} [Fintype α] [Preorder ι] {u w : α → ι} (huw : u ≤ w) {p : ι → Prop} [DecidablePred p] (hp : Antitone p) :
    (Finset.univ.filter fun l => p (w l)).card ≤ (Finset.univ.filter fun l => p (u l)).card :=
  Finset.card_filter_le_card_filter_of_le _ huw hp

/-- `Finset.card_filter_lt_lt_card_filter_lt` -/
example {I : Type*} [Preorder I] [Fintype I] [DecidableRel ((· < ·) : I → I → Prop)] {i j : I} (h : i < j) :
    (Finset.univ.filter (· < i)).card < (Finset.univ.filter (· < j)).card :=
  Finset.card_filter_lt_lt_card_filter_lt (Finset.mem_univ i) h

/-- `Finsupp.sum_single_one_apply` -/
example {α ι : Type*} [Fintype ι] [DecidableEq α] (f : ι → α) (a : α) :
    (∑ t, Finsupp.single (f t) 1 : α →₀ ℕ) a = (Finset.univ.filter fun t => f t = a).card :=
  Finsupp.sum_single_one_apply _ f a

/-- `Real.sum_Ioc_zero_one_div_sq_natCast_le` -/
example (n : ℕ) : ∑ k ∈ Finset.Ioc 0 n, (1 : ℝ) / k ^ 2 ≤ Real.pi ^ 2 / 6 := Real.sum_one_div_natCast_sq_le _

/-- `exists_isCompl_finset_sup_of_isAtom` -/
example {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {ι : Type*} [Fintype ι] {N : ι → α} (hN : ∀ i, IsAtom (N i))
    (htop : Finset.univ.sup N = ⊤) (x : α) : ∃ s : Finset ι, IsCompl x (s.sup N) :=
  (exists_isCompl_finset_sup_of_isAtom (fun i _ => hN i) htop x).imp fun _ => And.right

/-! ## Semilinear maps instead of linear maps -/

/-- `Submodule.exists_apply_ne_zero_of_mem_span` -/
example {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {s : Set M} {x : M}
    (hx : x ∈ Submodule.span R s) (f : M →ₗ[R] N) (ne_zero : f x ≠ 0) : ∃ y ∈ s, f y ≠ 0 :=
  Submodule.exists_apply_ne_zero_of_mem_span hx f ne_zero

/-- `MultilinearMap.map_mem_of_mem_span` -/
example {R κ M N : Type*} [CommSemiring R] [Fintype κ] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (.id R) (fun _ : κ => M) N) {G : κ → Set M} {W : Submodule R N} (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W)
    {y : κ → M} (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W :=
  MultilinearMap.map_mem_of_mem_span f hG hy

/-! ## Any ordered field instead of `ℝ`, and points arbitrarily far out instead of all points far out -/

/-- `ConvexOn.le_of_eventually_le_on_ray` -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {S : Set E} (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S) {M : ℝ}
    (far : ∀ᶠ t : ℝ in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) : f y ≤ f x :=
  ConvexOn.le_of_frequently_le_on_ray hf hx far.frequently

/-- `ConvexOn.eq_of_forall_le` -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (le : ∀ x, f x ≤ M) (x y : E) :
    f x = f y :=
  ConvexOn.eq_of_forall_le hf le x y

/-- `ConvexOn.monotoneOn_of_eventually_le` -/
example {m : ℝ → ℝ} {a C : ℝ} (hm : ConvexOn ℝ (Set.Iic a) m) (le : ∀ᶠ x in atBot, m x ≤ C) : MonotoneOn m (Set.Iic a) :=
  ConvexOn.monotoneOn_of_frequently_le hm le.frequently

/-- `ConvexOn.apply_add_eq_of_le_on_line` -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {v : E} {c : ℝ}
    (line : ∀ t : ℝ, f (t • v) ≤ t * c) (x : E) : f (x + v) = f x + c :=
  ConvexOn.apply_add_eq_of_le_on_line hf line x

/-! ## Weaker classes -/

/-- `Matrix.mul_apply_mem` -/
example {A : Type*} [CommRing A] {σ κ μ ν : Type*} [SetLike σ A] [SubsemiringClass σ A] {T : σ} [Fintype μ] {M : Matrix κ μ A}
    {N : Matrix μ ν A} (hM : ∀ i k, M i k ∈ T) (hN : ∀ k j, N k j ∈ T) (i : κ) (j : ν) : (M * N) i j ∈ T :=
  Matrix.mul_apply_mem hM hN i j

/-- `Matrix.mul_apply_eq_zero` -/
example {A : Type*} [CommRing A] {κ μ ν : Type*} [Fintype μ] {M : Matrix κ μ A} {N : Matrix μ ν A} {i : κ} {j : ν}
    (h : ∀ k, M i k = 0 ∨ N k j = 0) : (M * N) i j = 0 :=
  Matrix.mul_apply_eq_zero h

/-- `Module.End.map_aeval` -/
example {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {f : Module.End R V}
    {g : Module.End R W} {T : V →ₗ[R] W} (eq : ∀ v, T (f v) = g (T v)) (p : Polynomial R) (v : V) :
    T (Polynomial.aeval f p v) = Polynomial.aeval g p (T v) :=
  Module.End.map_aeval eq p v

/-- `Submodule.finrank_map_of_injective` -/
example {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (S : Submodule K V) : Module.finrank K (S.map f) = Module.finrank K S :=
  Submodule.finrank_map_of_injective hf S

/-! ## From the near-misses of the antiunifier -/

/-- `Relation.Square.reflTransGen_of_reflTransGen` -/
example {α : Type*} {r s : α → α → Prop} (h : Relation.Square r (ReflTransGen s) (ReflTransGen s) (ReflTransGen r)) :
    Relation.Square (ReflTransGen r) (ReflTransGen s) (ReflTransGen s) (ReflTransGen r) :=
  h.reflTransGen_left_of_reflTransGen

/-! ## Cases of one theorem of Mathlib or Lean, which are out -/

/-- `Real.logb_two_mono` -/
example {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Real.logb 2 x ≤ Real.logb 2 y := Real.logb_le_logb_of_le one_lt_two hx h

/-- `Dioph.diophFn_const` -/
example {α : Type} (c : ℕ) : Dioph.DiophFn fun _ : α → ℕ => c := Dioph.const_dioph c

/-- `Finset.notMem_union_of_notMem_of_notMem` -/
example {α : Type*} [DecidableEq α] {a : α} {s t : Finset α} (hs : a ∉ s) (ht : a ∉ t) : a ∉ s ∪ t := Finset.notMem_union.2 ⟨hs, ht⟩

/-- `Fintype.card_pos_of_elem` -/
example {α : Type*} [Fintype α] (a : α) : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩

/-- `Fintype.sum_univ_le_card_mul` -/
example {ι : Type*} [Fintype ι] {f : ι → ℕ} {c : ℕ} (h : ∀ i, f i ≤ c) : ∑ i, f i ≤ Fintype.card ι * c :=
  Finset.sum_le_card_nsmul _ _ _ fun i _ => h i

/-- `List.length_ite_le` -/
example {α : Type*} (p : Prop) [Decidable p] {l l' : List α} {n : ℕ} (h : l.length ≤ n) (h' : l'.length ≤ n) :
    (if p then l else l').length ≤ n :=
  iteInduction (motive := (List.length · ≤ n)) (fun _ => h) fun _ => h'

/-! ## The second run: lemmas on groups, stated for finite groups or primitive actions before -/

section
variable {G : Type*} [Group G]

/-- `Subgroup.IsSubnormal.sup` -/
example [Finite G] {A B : Subgroup G} (hA : A.IsSubnormal) (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal :=
  Subgroup.IsSubnormal.sup hA hB

/-- `Subgroup.isSubnormal_iSup` -/
example [Finite G] {ι : Sort*} {A : ι → Subgroup G} (hA : ∀ i, (A i).IsSubnormal) : (⨆ i, A i).IsSubnormal :=
  Subgroup.isSubnormal_iSup hA

/-- `Subgroup.isSubnormal_iSup_of_forall_le`, which is out. It does not need the hypotheses on `K`. -/
example [WellFoundedGT (Subgroup G)] {ι : Sort*} {A : ι → Subgroup G} (hA : ∀ i, (A i).IsSubnormal) : (⨆ i, A i).IsSubnormal :=
  Subgroup.isSubnormal_iSup hA

/-- `Subgroup.isSubnormal_sup_of_forall_ne_top`, which is out. It does not need the hypothesis on proper subgroups. -/
example [WellFoundedGT (Subgroup G)] {A B : Subgroup G} (hA : A.IsSubnormal) (hB : B.IsSubnormal) : (A ⊔ B).IsSubnormal :=
  Subgroup.IsSubnormal.sup hA hB

/-- `exists_isConj_of_ncard_le_sum_index` -/
example [Finite G] {ι : Type*} [Fintype ι] {r : ι → G} {s : Set G}
    (hs : ∀ x ∈ s, ∀ y, IsConj x y → y ∈ s) (hr : ∀ i, r i ∈ s) (hne : Pairwise fun i j => ¬ IsConj (r i) (r j))
    (hsum : s.ncard ≤ ∑ i, (Subgroup.centralizer {r i}).index) {x : G} (hx : x ∈ s) : ∃ i, IsConj (r i) x :=
  exists_isConj_of_ncard_le_sum_index s.toFinite hs hr hne hsum hx

/-- `IsPGroup.exists_mem_orderOf_eq_mem_center` -/
example [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {K : Subgroup G} [K.Normal] (hK : K ≠ ⊥) :
    ∃ z ∈ K, orderOf z = p ∧ z ∈ Subgroup.center G :=
  IsPGroup.exists_mem_orderOf_eq_mem_center hG hK

/-- `Sylow.exists_le_of_not_dvd_index` -/
example [Finite G] {p : ℕ} [Fact p.Prime] {U : Subgroup G} (hU : ¬ p ∣ U.index) : ∃ P : Sylow p G, (P : Subgroup G) ≤ U :=
  Sylow.exists_le_of_not_dvd_index hU

/-- `MulAction.isPretransitive_of_normal` -/
example {X : Type*} [MulAction G X] [FaithfulSMul G X] [MulAction.IsPreprimitive G X] {K : Subgroup G} [K.Normal] (hK : K ≠ ⊥) :
    MulAction.IsPretransitive K X :=
  MulAction.isPretransitive_of_normal hK

end

/-! ## The second run: out, because they hold for any function of `f` and say nothing about sums or integrals -/

/-- `HasSum.of_eq` -/
example {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ι → M} {a b : M} (h : HasSum f a) (e : a = b) : HasSum f b := e ▸ h

/-- `MeasureTheory.integral_congr` -/
example {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {f g : α → ℝ} (h : ∀ a, f a = g a) :
    ∫ a, f a ∂μ = ∫ a, g a ∂μ :=
  congrArg _ (funext h)

/-! ## The third run: a short exact sequence is one argument, `GroupExtension`, and no longer six hypotheses -/

section
variable {L L' M M' N N' : Type*} [CommGroup L] [CommGroup L'] [CommGroup M] [CommGroup M'] [Group N] [Group N']
  {a : L →* L'} {a' : L' →* L} {b : M →* M'} {b' : M' →* M} {c : N →* N'} {c' : N' →* N}
  {f : L →* M} {f' : L' →* M'} {g : M →* N} {g' : M' →* N'}

/-- `MonoidHom.relIndex_range_ker_mul_of_exact`, now `GroupExtension.relIndex_range_ker_mul` -/
example (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f')
    (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) :
    b'.range.relIndex b.ker * (a.range.relIndex a'.ker * c.range.relIndex c'.ker) =
      b.range.relIndex b'.ker * (a'.range.relIndex a.ker * c'.range.relIndex c.ker) :=
  GroupExtension.relIndex_range_ker_mul ⟨f, g, hf, hfg, hg⟩ ⟨f', g', hf', hfg', hg'⟩ hab hab' hbc hbc' h h'

/-- `MonoidHom.relIndex_range_ker_dvd_mul_left`, now `GroupExtension.relIndex_range_ker_dvd_mul_left` -/
example (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f')
    (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) :
    c'.range.relIndex c.ker ∣ b'.range.relIndex b.ker * a.range.relIndex a'.ker :=
  GroupExtension.relIndex_range_ker_dvd_mul_left ⟨f, g, hf, hfg, hg⟩ ⟨f', g', hf', hfg', hg'⟩ hab hab' hbc hbc' h h'

/-- `MonoidHom.relIndex_range_ker_dvd_mul_right`, now `GroupExtension.relIndex_range_ker_dvd_mul_right` -/
example (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g) (hg' : Function.Surjective g')
    (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f) (hab' : f.comp a' = b'.comp f')
    (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (h : b'.range ≤ b.ker) (h' : b.range ≤ b'.ker) :
    a'.range.relIndex a.ker ∣ b'.range.relIndex b.ker * c.range.relIndex c'.ker :=
  GroupExtension.relIndex_range_ker_dvd_mul_right ⟨f, g, hf, hfg, hg⟩ ⟨f', g', hf', hfg', hg'⟩ hab hab' hbc hbc' h h'

/-- `MonoidHom.relIndex_range_ker_mul_of_finite_left`, now `GroupExtension.relIndex_range_ker_mul_of_finite_left` -/
example [Finite L] (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g)
    (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f)
    (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (ha : a'.range ≤ a.ker)
    (ha' : a.range ≤ a'.ker) (hb : b'.range ≤ b.ker) (hb' : b.range ≤ b'.ker) :
    b'.range.relIndex b.ker * c.range.relIndex c'.ker * Nat.card L' =
      b.range.relIndex b'.ker * c'.range.relIndex c.ker * Nat.card L :=
  GroupExtension.relIndex_range_ker_mul_of_finite_left ⟨f, g, hf, hfg, hg⟩ ⟨f', g', hf', hfg', hg'⟩ hab hab' hbc hbc' ha ha' hb hb'

/-- `MonoidHom.relIndex_range_ker_mul_of_finite_right`, now `GroupExtension.relIndex_range_ker_mul_of_finite_right` -/
example [Finite N] (hf : Function.Injective f) (hf' : Function.Injective f') (hg : Function.Surjective g)
    (hg' : Function.Surjective g') (hfg : f.range = g.ker) (hfg' : f'.range = g'.ker) (hab : f'.comp a = b.comp f)
    (hab' : f.comp a' = b'.comp f') (hbc : g'.comp b = c.comp g) (hbc' : g.comp b' = c'.comp g') (hb : b'.range ≤ b.ker)
    (hb' : b.range ≤ b'.ker) (hc : c'.range ≤ c.ker) (hc' : c.range ≤ c'.ker) :
    b'.range.relIndex b.ker * a.range.relIndex a'.ker * Nat.card N' =
      b.range.relIndex b'.ker * a'.range.relIndex a.ker * Nat.card N :=
  GroupExtension.relIndex_range_ker_mul_of_finite_right ⟨f, g, hf, hfg, hg⟩ ⟨f', g', hf', hfg', hg'⟩ hab hab' hbc hbc' hb hb' hc hc'

/-- `Subgroup.relIndex_range_sup_comap`, now `Subgroup.relIndex_sup_comap` for any subgroup of the kernel -/
example {K : Subgroup M} {K' : Subgroup M'} (h : b'.range ≤ b.ker) (hd : K.map b ≤ K') :
    (b'.range ⊔ K).relIndex (K'.comap b) = (b'.range ⊔ K ⊓ b.ker).relIndex b.ker * (K.map b).relIndex (b.range ⊓ K') := by
  rw [Subgroup.relIndex_sup_comap h hd, ← sup_inf_assoc_of_le K h, _root_.Subgroup.inf_relIndex_right]

/-- `Subgroup.relIndex_map_inf_ker`, now `Subgroup.relIndex_inf_eq_relIndex_inf_mul` for any three subgroups -/
example {M M' : Type*} [Group M] [Group M'] {d : M →* M'} {e : M' →* M} {K : Subgroup M} {K' : Subgroup M'} (h : e.range ≤ d.ker) :
    (K'.map e).relIndex (K ⊓ d.ker) = (K'.map e).relIndex (e.range ⊓ K) * e.range.relIndex (K ⊓ d.ker) :=
  Subgroup.relIndex_inf_eq_relIndex_inf_mul (_root_.Subgroup.map_le_range _ _) h

end

end Paclib
