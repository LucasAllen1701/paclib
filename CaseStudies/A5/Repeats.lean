/-
Copyright (c) 2026 paclib contributors. Released under Apache 2.0 license.

The statements are from https://github.com/anthropics/formal-math (commit 6bb031d) and
https://github.com/openai/math (commit 25d68c0), both Apache 2.0.
-/
import Mathlib
import Paclib.Algebra.BigOperators.Fin
import Paclib.Algebra.BigOperators.Group.Finset.Basic
import Paclib.Algebra.BigOperators.Group.List.Basic
import Paclib.Algebra.BigOperators.Intervals
import Paclib.Algebra.BigOperators.Ring.Finset
import Paclib.Algebra.BigOperators.Ring.List
import Paclib.Algebra.EuclideanDomain.Int
import Paclib.Algebra.Field.Defs
import Paclib.Algebra.Field.ZMod
import Paclib.Algebra.Group.Basic
import Paclib.Algebra.Group.Fin.Basic
import Paclib.Algebra.Group.Nat.Even
import Paclib.Algebra.MvPolynomial.Equiv
import Paclib.Algebra.Order.BigOperators.Group.Finset
import Paclib.Algebra.Order.BigOperators.Group.List
import Paclib.Algebra.Order.BigOperators.Group.Multiset
import Paclib.Algebra.Order.Field.Basic
import Paclib.Algebra.Order.Group.Unbundled.Int
import Paclib.Algebra.Order.Ring.Abs
import Paclib.Algebra.Order.Ring.Defs
import Paclib.Algebra.Polynomial.Inductions
import Paclib.Algebra.Ring.Defs
import Paclib.Algebra.Ring.Nat
import Paclib.Analysis.Complex.ExponentialBounds
import Paclib.Analysis.SpecialFunctions.Log.Base
import Paclib.Analysis.SpecialFunctions.Log.Basic
import Paclib.Analysis.SpecialFunctions.Pow.Real
import Paclib.Basic.Real.Basic
import Paclib.Data.Fin.Basic
import Paclib.Data.Fin.Tuple.Basic
import Paclib.Data.Finset.Lattice.Basic
import Paclib.Data.Finsupp.Multiset
import Paclib.Data.Finsupp.Weight
import Paclib.Data.Fintype.Card
import Paclib.Data.Fintype.Prod
import Paclib.Data.List.Basic
import Paclib.Data.List.FinRange
import Paclib.Data.List.GetD
import Paclib.Data.List.OfFn
import Paclib.Data.Nat.Basic
import Paclib.Data.Nat.Cast.Order.Ring
import Paclib.Data.Nat.Choose.Basic
import Paclib.Data.Nat.Digits.Lemmas
import Paclib.Data.Nat.Factorial.Basic
import Paclib.Data.Nat.Factorial.Cast
import Paclib.Data.Nat.Log
import Paclib.Data.Nat.Size
import Paclib.Data.Option.Basic
import Paclib.Data.PNat.Basic
import Paclib.Data.Rat.Cast.Order
import Paclib.Data.ZMod.Defs
import Paclib.GroupTheory.Perm.Fin
import Paclib.Logic.Equiv.Defs
import Paclib.Logic.Equiv.Fin.Rotate
import Paclib.Logic.Function.Basic
import Paclib.NumberTheory.ZetaValues
import Paclib.Order.Lattice
import Paclib.RingTheory.Jacobson.Ring

/-!
# The repeated statements of the VP ≠ VNP and ETH projects, from paclib and Mathlib

Written by `scripts/au/a5/library.py`. Each statement of `docs/A5-lemmas.md` that `exact?` did not prove follows from the lemma
named above it. The number is its place in that list.
-/

set_option linter.all false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12

namespace Paclib

/-! ### `Equiv.extend_eq_symm` -/

-- 256
example : ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (e : α ≃ β) (f : α → γ) (frame : β → γ), Function.extend (⇑e) f frame = fun b => f (e.symm b) := by
  intros
  exact Equiv.extend_eq_symm _ _ _

/-! ### `Fin.coe_finRotate_symm_zero` -/

-- 234
example : ∀ {D : ℕ} [x1 : NeZero D], ↑((Equiv.symm (finRotate D)) 0) = D - 1 := by
  intros
  exact Fin.coe_finRotate_symm_zero

/-! ### `Fin.finRotate_ne` -/

-- 230
example : ∀ {D : ℕ} (j : Fin D), 1 < D → (finRotate D) j ≠ j := by
  intros
  exact Fin.finRotate_ne ‹_› _

/-! ### `Fin.ne_of_le_of_lt` -/

-- 28
example : ∀ (i j : Fin 40), 16 ≤ ↑i → ↑j < 16 → i ≠ j := by
  intros
  exact Fin.ne_of_le_of_lt ‹_› ‹_›

/-! ### `Fin.not_exists_castAdd_eq_of_le` -/

-- 259
example : ∀ (i : Fin 40), 16 ≤ ↑i → ¬∃ j, Fin.castAdd 32 j = i := by
  intros
  rename_i h; exact Fin.not_exists_castAdd_eq_of_le (n := 8) (m := 32) (le_trans (by norm_num) h)

-- 260
example : ∀ (i : Fin 40), 16 ≤ ↑i → ¬∃ j, Fin.castAdd 24 j = i := by
  intros
  exact Fin.not_exists_castAdd_eq_of_le (n := 16) (m := 24) ‹_›

/-! ### `Fin.ofNat_add_one` -/

-- 226
example : ∀ {w : ℕ} (k : ℕ), Fin.ofNat (2 ^ w) k + 1 = Fin.ofNat (2 ^ w) (k + 1) := by
  intros
  exact Fin.ofNat_add_one _

-- 229
example : ∀ {w : ℕ} (i : ℕ), Fin.ofNat (2 ^ w) i + 1 = Fin.ofNat (2 ^ w) (i + 1) := by
  intros
  exact Fin.ofNat_add_one _

/-! ### `Fin.sub_one_ne_left` -/

-- 110
example : ∀ {h : ℕ} (k : Fin h) [x2 : NeZero h], 2 ≤ h → k - 1 ≠ k := by
  intros
  exact Fin.sub_one_ne_left (by omega) _

/-! ### `Fin.update_append_castAdd` -/

-- 21
example : ∀ {a b : ℕ} {α : Type u_1} (f : Fin a → α) (g : Fin b → α) (i : Fin a) (x : α), Function.update (Fin.append f g) (Fin.castAdd b i) x = Fin.append (Function.update f i x) g := by
  intros
  exact Fin.update_append_castAdd _ _ _ _

/-! ### `Fin.update_append_natAdd` -/

-- 22
example : ∀ {a b : ℕ} {α : Type u_1} (f : Fin a → α) (g : Fin b → α) (i : Fin b) (x : α), Function.update (Fin.append f g) (Fin.natAdd a i) x = Fin.append f (Function.update g i x) := by
  intros
  exact Fin.update_append_natAdd _ _ _ _

/-! ### `Finset.notMem_union_of_notMem_of_notMem` -/

-- 258
example : ∀ {R : Type} [x1 : DecidableEq R] {i : R} {left right : Finset R}, i ∉ right → i ∉ left → i ∉ left ∪ right := by
  intros
  exact Finset.notMem_union_of_notMem_of_notMem ‹_› ‹_›

-- 261
example : ∀ {α : Type u_1} [x1 : DecidableEq α] {a : α} {s t : Finset α}, a ∉ s → a ∉ t → a ∉ s ∪ t := by
  intros
  exact Finset.notMem_union_of_notMem_of_notMem ‹_› ‹_›

/-! ### `Finset.sum_div_const_le_sum_div` -/

-- 108
example : ∀ {ι : Type u_1} (s : Finset ι) (f : ι → ℕ) (d : ℕ), ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  intros
  exact Finset.sum_div_const_le_sum_div _ _ _

/-! ### `Finset.sum_mul_le_sum_mul_mul` -/

-- 206
example : ∀ {θ β : ℕ → ℕ} {k n : ℕ} {a : ℕ → ℕ} (i : ℕ), (∀ m < i, m < k → a m ≤ β m * n) → i < k → ∑ i' ∈ Finset.range i, 2 * θ (i - i') * a i' ≤ (∑ i' ∈ Finset.range i, 2 * θ (i - i') * β i') * n := by
  intros
  rename_i h hk; exact Finset.sum_mul_le_sum_mul_mul fun m hm => h m (Finset.mem_range.1 hm) ((Finset.mem_range.1 hm).trans hk)

/-! ### `Finset.sum_powerset_const_pow_card` -/

-- 143
example : ∀ {α : Type} (T : Finset α), ∑ S ∈ T.powerset, (-2) ^ S.card = (-1) ^ T.card := by
  intros
  rw [Finset.sum_powerset_const_pow_card]; norm_num

/-! ### `Finset.sum_sq_nonneg` -/

-- 272
example : ∀ {α : Type u_1} (s : Finset α) (b : α → ℝ), 0 ≤ ∑ i ∈ s, b i ^ 2 := by
  intros
  exact Finset.sum_sq_nonneg _ _

/-! ### `Finset.two_mul_card_filter_lt_add_card` -/

-- 134
example : ∀ {γ : Type} [x1 : Fintype γ] [x2 : LinearOrder γ] {d B b : ℕ}, Fintype.card γ = d → Finset.card (α := γ × γ) {k | k.1 < k.2} * b ≤ d * B + d ^ 2 * b := by
  intros
  rename_i d B b h; have h1 := Finset.two_mul_card_filter_lt_add_card (α := ‹Type›); subst h; exact (Nat.mul_le_mul_right b (by omega)).trans (Nat.le_add_left _ _)

-- 302
example : ∀ {K : ℕ}, 1 ≤ K → 2 * Finset.card (α := Fin K × Fin K) {p | p.1 < p.2} < K ^ 2 := by
  intros
  rename_i K h; have h1 := Finset.two_mul_card_filter_lt_add_card (α := Fin K); rw [Fintype.card_fin] at h1; omega

/-! ### `Finsupp.degree_sub_single_one_add_one` -/

-- 82
example : ∀ {X : Type} (α : X →₀ ℕ), ∀ i ∈ α.support, Finsupp.degree (α - Finsupp.single i 1) + 1 = Finsupp.degree α := by
  intros
  exact Finsupp.degree_sub_single_one_add_one ‹_›

/-! ### `Fintype.card_pos_of_elem` -/

-- 45
example : ∀ {J : Type u_1} [x1 : Fintype J] (a : J), 0 < Fintype.card J := by
  intros
  exact Fintype.card_pos_of_elem ‹_›

/-! ### `Fintype.card_prod_le_sq` -/

-- 285
example : ∀ {Y P : ℕ}, P ≤ Y → Fintype.card (Fin P × Fin P) ≤ Y ^ 2 := by
  intros
  exact Fintype.card_prod_le_sq (by simpa using ‹_›)

/-! ### `Fintype.natCast_card_pos` -/

-- 7
example : ∀ {β : Type} [x1 : Fintype β] [x2 : Nonempty β], (0 : ℝ) < ↑(Fintype.card β) := by
  intros
  exact Fintype.natCast_card_pos

-- 273
example : ∀ {G : Type u_1} [x1 : Group G] [x2 : Fintype G], (0 : ℝ) < ↑(Fintype.card G) := by
  intros
  exact Fintype.natCast_card_pos

/-! ### `Fintype.sum_univ_le_card_mul` -/

-- 301
example : ∀ {g : ℕ} {c : Fin g → Fin g → ℕ} {P : ℕ}, (∀ (a : Fin g), ∑ b ∈ Finset.univ.erase a, c a b ≤ P) → ∑ a, ∑ b ∈ Finset.univ.erase a, c a b ≤ g * P := by
  intros
  rename_i h; exact (Fintype.sum_univ_le_card_mul h).trans_eq (by rw [Fintype.card_fin])

/-! ### `Function.extend_eq` -/

-- 10
example : ∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} (f : A → B) (g : B → C), Function.extend f (g ∘ f) g = g := by
  intros
  exact Function.extend_eq (by simp_all) (by simp)

-- 26
example : ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} (f : α ↪ β) (values : α → γ) (frame : β → γ), (∀ (i : α), frame (f i) = values i) → Function.extend (⇑f) values frame = frame := by
  intros
  exact Function.extend_eq (by simp_all) (by simp)

-- 78
example : ∀ {α β γ : Type} (f : α → β) (g : β → γ), Function.Injective f → Function.extend f (g ∘ f) g = g := by
  intros
  exact Function.extend_eq (by simp_all) (by simp)

-- 237
example : ∀ {α : Type u_1} {β : Type u_2} {γ : Type u_3} {f : α → β} (inner : α → γ) (frame target : β → γ), (∀ (i : α), target (f i) = inner i) → Function.Injective f → (∀ (i : β), (¬∃ j, f j = i) → target i = frame i) → Function.extend f inner frame = target := by
  intros
  exact Function.extend_eq ‹_› ‹_›

/-! ### `Function.ne_of_not_exists_eq` -/

-- 271
example : ∀ {μ : Type u_1} {κ : Type u_2} {ι : Type u_3} (e : μ × κ ↪ ι) (i : ι), (¬∃ x, e x = i) → ∀ (y : μ × κ), i ≠ e y := by
  intros
  exact Function.ne_of_not_exists_eq ‹_› _

/-! ### `Int.ediv_natCast_eq_ite` -/

-- 120
example : ∀ (a : ℤ) (b : ℕ), a / ↑b = if 0 ≤ a then ↑(a.toNat / b) else if b = 0 then 0 else -↑((a.natAbs - 1) / b + 1) := by
  intros
  exact_mod_cast Int.ediv_natCast_eq_ite _ _

/-! ### `Int.emod_natCast_eq_ite` -/

-- 142
example : ∀ (a : ℤ) (b : ℕ), a % ↑b = if 0 ≤ a then ↑(a.toNat % b) else if b = 0 then a else ↑(b - 1 - (a.natAbs - 1) % b) := by
  intros
  rename_i a b; have := Int.emod_natCast_eq_ite a b; split_ifs at this ⊢ with h1 h2 <;> first | exact this | (have := Nat.mod_lt (a.natAbs - 1) (Nat.pos_of_ne_zero h2); omega)

/-! ### `Int.natAbs_le_of_abs_le_natCast` -/

-- 137
example : ∀ {z : ℤ} {B : ℕ}, |z| ≤ 2 ^ B → z.natAbs < 2 ^ (B + 1) := by
  intros
  exact (Int.natAbs_le_of_abs_le_natCast (by exact_mod_cast ‹_›)).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))

-- 167
example : ∀ {z : ℤ} {n : ℕ}, |z| ≤ 2 ^ n → z.natAbs ≤ 2 ^ n := by
  intros
  exact Int.natAbs_le_of_abs_le_natCast (by exact_mod_cast ‹_›)

/-! ### `Int.natCast_natAbs_lt` -/

-- 160
example : ∀ {v : ℤ} {m : ℕ}, |v| < (2 : ℤ) ^ m → ↑v.natAbs < (2 : ℤ) ^ m := by
  intros
  exact Int.natCast_natAbs_lt ‹_›

/-! ### `List.IsPrefix.getD_congr` -/

-- 119
example : ∀ {l₁ l₂ : List Bool} {i : ℕ}, l₁ <+: l₂ → i < l₁.length → l₂.getD i false = l₁.getD i false := by
  intros
  exact List.IsPrefix.getD_congr ‹_› ‹_› _

/-! ### `List.Nodup.sum_map` -/

-- 241
example : ∀ {K : Type u_6} [x1 : DecidableEq K] [x2 : Fintype K] (xs : List K) (f : K → ℚ), (∀ (x : K), x ∈ xs) → xs.Nodup → (List.map f xs).sum = ∑ x, f x := by
  intros
  exact List.Nodup.sum_map ‹_› ‹_› _

/-! ### `List.any_false` -/

-- 11
example : ∀ (records : List (List Bool)), (records.any fun x => false) = false := by
  intros
  exact List.any_false _

/-! ### `List.decide_drop_length_sub_ne_nil` -/

-- 276
example : ∀ {Γ : Type} (T : ℕ) (l : List Γ), ∀ j ∈ Finset.range (l.length + 1), decide (List.drop (l.length - j) l ≠ []) = decide (0 < j) := by
  intros
  exact List.decide_drop_length_sub_ne_nil (Finset.mem_range_succ_iff.1 ‹_›)

/-! ### `List.exists_map_eq` -/

-- 27
example : ∀ {α : Type u_1} {β : Type u_2} (f : α → β) (ys : List β), (∀ y ∈ ys, ∃ x, f x = y) → ∃ xs, List.map f xs = ys := by
  intros
  exact List.exists_map_eq ‹_›

/-! ### `List.foldl_headD_or` -/

-- 255
example : ∀ (ranks : List ℕ) (reject : ℕ → Bool) (b : Bool), List.foldl (fun word rank => [word.headD false || reject rank]) [b] ranks = [b || ranks.any reject] := by
  intros
  exact List.foldl_headD_or _ _ _

/-! ### `List.length_eq_card` -/

-- 239
example : ∀ {K : Type u_6} [x1 : DecidableEq K] [x2 : Fintype K] (xs : List K), (∀ (x : K), x ∈ xs) → xs.Nodup → xs.length = Fintype.card K := by
  intros
  exact List.length_eq_card ‹_› ‹_›

/-! ### `List.length_flatMap_le_length_mul` -/

-- 40
example : ∀ {α : Type u_1} {β : Type u_2} (w : List α) (e : α → List β) (c : ℕ), (∀ a ∈ w, (e a).length ≤ c) → (List.flatMap e w).length ≤ w.length * c := by
  intros
  exact List.length_flatMap_le_length_mul ‹_›

/-! ### `List.length_flatMap_of_length_eq` -/

-- 248
example : ∀ {C : Type u_1} (encode : C → List Bool) (W : ℕ) (xs : List C), (∀ (x : C), (encode x).length = W) → (List.flatMap encode xs).length = xs.length * W := by
  intros
  exact List.length_flatMap_of_length_eq fun _ _ => by simp_all

/-! ### `List.length_flatten_ofFn` -/

-- 322
example : ∀ {K lam : ℕ} (w : Fin K) (θ : Fin K → List Bool), θ w = [] → (∀ (u : Fin K), u ≠ w → (θ u).length = lam) → (List.ofFn θ).flatten.length = (K - 1) * lam := by
  intros
  exact List.length_flatten_ofFn ‹_› ‹_›

/-! ### `List.length_flatten_of_length_eq` -/

-- 76
example : ∀ (earlier : List (List Bool)) (width : ℕ), (∀ row ∈ earlier, row.length = width) → earlier.flatten.length = earlier.length * width := by
  intros
  exact List.length_flatten_of_length_eq ‹_›

-- 251
example : ∀ (B : ℕ) (words : List (List Bool)), (∀ word ∈ words, word.length = B) → words.flatten.length = words.length * B := by
  intros
  exact List.length_flatten_of_length_eq ‹_›

/-! ### `List.length_ite_le` -/

-- 250
example : ∀ (P : Prop) [x1 : Decidable P] (x y : List Bool) (M : ℕ), y.length ≤ M → x.length ≤ M → (if P then x else y).length ≤ M := by
  intros
  exact List.length_ite_le _ ‹_› ‹_›

/-! ### `List.lookup_cons_prodMk_of_ne` -/

-- 254
example : ∀ (query key value : List Bool) (rest : List (List Bool × List Bool)), key ≠ query → List.lookup query ((key, value) :: rest) = List.lookup query rest := by
  intros
  exact List.lookup_cons_prodMk_of_ne ‹_› _ _

/-! ### `List.map_val_finRange` -/

-- 75
example : ∀ (m : ℕ), List.map Fin.val (List.finRange m) = List.range' 0 (List.finRange m).length := by
  intros
  simpa using List.map_val_finRange _

-- 223
example : ∀ (N : ℕ), List.map Fin.val (List.finRange N) = List.range' 0 N := by
  intros
  simpa using List.map_val_finRange _

/-! ### `List.mem_flatten_of_mem_getD_nil` -/

-- 136
example : ∀ {γ : Type} {T : List (List γ)} {i : ℕ} {L : γ}, L ∈ T.getD i [] → L ∈ T.flatten := by
  intros
  exact List.mem_flatten_of_mem_getD_nil ‹_›

/-! ### `List.ofFn_eq_flatten` -/

-- 102
example : ∀ {A : Type u_1} {m n : ℕ} (f : Fin (m * n) → A), List.ofFn f = (List.ofFn fun i => List.ofFn fun j => f (finProdFinEquiv (i, j))).flatten := by
  intros
  exact List.ofFn_eq_flatten _

/-! ### `List.replicate_append_cons` -/

-- 103
example : ∀ (n : ℕ) (tail : List Bool), List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  intros
  exact List.replicate_append_cons _ _ _

-- 252
example : ∀ (k : ℕ) (acc : List Bool), List.replicate k false ++ false :: acc = List.replicate (k + 1) false ++ acc := by
  intros
  exact List.replicate_append_cons _ _ _

/-! ### `List.replicate_eq_replicate_iff` -/

-- 249
example : ∀ {D : ℕ} {x y : Fin D}, List.replicate (↑x) true = List.replicate (↑y) true ↔ x = y := by
  intros
  exact List.replicate_eq_replicate_iff _

/-! ### `List.sum_map_div` -/

-- 77
example : ∀ {β : Type u_2} (xs : List β) (f : β → ℚ) (d : ℚ), (List.map (fun x => f x / d) xs).sum = (List.map f xs).sum / d := by
  intros
  exact List.sum_map_div _ _ _

/-! ### `List.sum_map_flatMap` -/

-- 128
example : ∀ {α β : Type} (l : List α) (g : α → List β) (φ : β → ℤ), (List.map φ (List.flatMap g l)).sum = (List.map (fun x ↦ (List.map φ (g x)).sum) l).sum := by
  intros
  exact List.sum_map_flatMap _ _ _

/-! ### `List.sum_map_le_length_mul` -/

-- 9
example : ∀ {ι : Type u_1} (l : List ι) (f : ι → ℕ) (c : ℕ), (∀ i ∈ l, f i ≤ c) → (List.map f l).sum ≤ l.length * c := by
  intros
  exact List.sum_map_le_length_mul (by simp_all)

-- 47
example : ∀ {A : Type u_2} (f : A → ℕ) (xs : List A) (T : ℕ), (∀ x ∈ xs, f x ≤ T) → (List.map f xs).sum ≤ xs.length * T := by
  intros
  exact List.sum_map_le_length_mul (by simp_all)

-- 245
example : ∀ (xs : List (List Bool)) (B : ℕ), (∀ x ∈ xs, x.length ≤ B) → (List.map List.length xs).sum ≤ xs.length * B := by
  intros
  exact List.sum_map_le_length_mul (by simp_all)

-- 253
example : ∀ {J : Type u_3} (xs : List J) (f : J → ℕ) (B : ℕ), (∀ (j : J), f j ≤ B) → (List.map f xs).sum ≤ xs.length * B := by
  intros
  exact List.sum_map_le_length_mul (by simp_all)

/-! ### `List.sum_map_le_mul_sum_map` -/

-- 296
example : ∀ (x0 : Type) (w w' : x0 → ℕ) (k : ℕ) (L : List x0), (∀ (x : x0), w' x ≤ k * w x) → (List.map w' L).sum ≤ k * (List.map w L).sum := by
  intros
  rename_i h; exact List.sum_map_le_mul_sum_map fun x _ => h x

/-! ### `List.sum_map_le_sum` -/

-- 311
example : ∀ {x0 : List ℕ+} {x1 : List ℤ}, List.Forall₂ (fun n k ↦ ↑↑n ≤ k) x0 x1 → (List.map (fun n ↦ ↑↑n) x0).sum ≤ x1.sum := by
  intros
  exact List.sum_map_le_sum ‹_›

/-! ### `List.sum_map_product` -/

-- 242
example : ∀ {A : Type u_6} {B : Type u_7} (xs : List A) (ys : List B) (f : A × B → ℚ), (List.map f (xs.product ys)).sum = (List.map (fun x => (List.map (fun y => f (x, y)) ys).sum) xs).sum := by
  intros
  exact List.sum_map_product _ _ _

/-! ### `List.take_append_append_of_length_eq` -/

-- 265
example : ∀ {M : ℕ} {g p c : List Bool}, g.length = M → List.take M (g ++ p ++ c) = g := by
  intros
  exact List.take_append_append_of_length_eq ‹_› _ _

/-! ### `List.zipWith_ofFn_ofFn` -/

-- 246
example : ∀ {A : Type u_1} {B : Type u_2} {C : Type u_3} (f : A → B → C) {d : ℕ} (a : Fin d → A) (b : Fin d → B), List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) := by
  intros
  exact List.zipWith_ofFn_ofFn _ _ _

/-! ### `Multiset.sum_erase_le` -/

-- 55
example : ∀ (π : Multiset ℕ) (l : ℕ), (π.erase l).sum ≤ π.sum := by
  intros
  exact Multiset.sum_erase_le _ _

/-! ### `Multiset.sum_sub_add` -/

-- 1
example : ∀ {E v k : ℕ} (π : E.Partition), Multiset.replicate k v ≤ π.parts → (π.parts - Multiset.replicate k v + Multiset.replicate k v).sum = π.parts.sum := by
  intros
  exact Multiset.sum_sub_add ‹_›

/-! ### `Multiset.toFinsupp_erase` -/

-- 129
example : ∀ (π : Multiset ℕ) (l : ℕ), Multiset.toFinsupp (π.erase l) = Multiset.toFinsupp π - Finsupp.single l 1 := by
  intros
  exact Multiset.toFinsupp_erase _ _

/-! ### `MvPolynomial.finSuccEquiv_rename_succ` -/

-- 231
example : ∀ {E : Type u_1} [x1 : Field E] {n : ℕ} (p : MvPolynomial (Fin n) E), (MvPolynomial.finSuccEquiv E n) ((MvPolynomial.rename Fin.succ) p) = Polynomial.C p := by
  intros
  exact MvPolynomial.finSuccEquiv_rename_succ _

/-! ### `Nat.add_mul_div_eq_of_lt` -/

-- 43
example : ∀ {x y M : ℕ}, y < M → (x * M + y) / M = x := by
  intros
  rw [add_comm, mul_comm]; exact Nat.add_mul_div_eq_of_lt ‹_› _

-- 188
example : ∀ (j : ℕ), (2 * j + 1) / 2 = j := by
  intros
  rw [add_comm]; exact Nat.add_mul_div_eq_of_lt one_lt_two _

-- 227
example : ∀ {n : ℕ} (x : Fin n) (h : ℕ), (↑x + n * h) / n = h := by
  intros
  exact Nat.add_mul_div_eq_of_lt (Fin.isLt _) _

/-! ### `Nat.add_mul_mod_eq_of_lt` -/

-- 228
example : ∀ {n : ℕ} (x : Fin n) (h : ℕ), (↑x + n * h) % n = ↑x := by
  intros
  exact Nat.add_mul_mod_eq_of_lt (Fin.isLt _) _

/-! ### `Nat.cast_choose_mul_factorial_mul_factorial` -/

-- 186
example : ∀ (n : ℕ) (p : ℕ × ℕ), p.1 + p.2 = n → (p.1 + p.2).choose p.2 * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial → HMul.hMul (α := ℚ) ↑(n.choose p.1) ↑p.1.factorial * ↑p.2.factorial = ↑n.factorial := by
  intros
  exact Nat.cast_choose_mul_factorial_mul_factorial ‹_›

/-! ### `Nat.cast_le_mul_cast_div_add_one` -/

-- 74
example : ∀ (n s : ℕ), n < (2 : ℕ) ^ s * (n / (2 : ℕ) ^ s + (1 : ℕ)) → ↑n ≤ (2 : ℝ) ^ s * ↑(n / (2 : ℕ) ^ s + (1 : ℕ)) := by
  intros
  exact_mod_cast Nat.cast_le_mul_cast_div_add_one (R := ℝ) (d := 2 ^ _) (by positivity) _

/-! ### `Nat.clog_le` -/

-- 44
example : ∀ (n : ℕ), Nat.clog 2 n ≤ n := by
  intros
  exact Nat.clog_le _ _

/-! ### `Nat.clog_two` -/

-- 141
example : ∀ (n : ℕ), Nat.clog 2 n = (n - 1).size := by
  intros
  exact Nat.clog_two _

/-! ### `Nat.clog_two_of_one_lt` -/

-- 247
example : ∀ (t : ℕ), 2 ≤ t → Nat.clog 2 t = (t - 1).log2 + 1 := by
  intros
  exact Nat.clog_two_of_one_lt ‹_›

/-! ### `Nat.digits_two` -/

-- 257
example : ∀ (n : ℕ), Nat.digits 2 n = List.map Bool.toNat n.bits := by
  intros
  exact Nat.digits_two _

/-! ### `Nat.eq_and_eq_of_mul_add_eq_mul_add` -/

-- 46
example : ∀ {n x x' y y' : ℕ}, y < n → y' < n → x * n + y = x' * n + y' → x = x' ∧ y = y' := by
  intros
  exact Nat.eq_and_eq_of_mul_add_eq_mul_add ‹_› ‹_› ‹_›

/-! ### `Nat.factorial_le_two_pow_mul_self` -/

-- 313
example : ∀ {h : ℕ}, h.factorial ≤ 2 ^ (h * h) := by
  intros
  exact Nat.factorial_le_two_pow_mul_self _

/-! ### `Nat.le_mul_pow` -/

-- 64
example : ∀ (K : ℕ), 2 ≤ K → K ≤ 3 * K ^ 8 := by
  intros
  exact Nat.le_mul_pow (by omega) (by omega) _

/-! ### `Nat.le_of_pow_le` -/

-- 92
example : ∀ {K n : ℕ}, K ^ 17 ≤ n → 1 ≤ K → K ≤ n := by
  intros
  exact Nat.le_of_pow_le (k := 17) (by norm_num) ‹_›

/-! ### `Nat.length_bits_le` -/

-- 100
example : ∀ (a : ℕ), a.bits.length ≤ a := by
  intros
  exact Nat.length_bits_le _

/-! ### `Nat.lt_div_add_one_mul` -/

-- 152
example : ∀ (k τ n : ℕ), 1 ≤ τ → k * n < (k * n / τ + 1) * τ := by
  intros
  exact Nat.lt_div_add_one_mul ‹_› _

/-! ### `Nat.lt_of_add_add_one_eq` -/

-- 111
example : ∀ {n : ℕ} (k j : ℕ), j + (k + 1) = n → j < n := by
  intros
  exact Nat.lt_of_add_add_one_eq ‹_›

/-! ### `Nat.mod_four` -/

-- 287
example : ∀ {md : ℕ}, md % 4 = (md.testBit 0).toNat + 2 * (md.testBit 1).toNat := by
  intros
  exact Nat.mod_four _

/-! ### `Nat.mul_add_lt_mul` -/

-- 15
example : ∀ {x y A M : ℕ}, x < A → y < M → x * M + y < A * M := by
  intros
  exact Nat.mul_add_lt_mul ‹_› ‹_›

-- 197
example : ∀ {n k v c : ℕ}, c < k → v < n → v * k + c < n * k := by
  intros
  exact Nat.mul_add_lt_mul ‹_› ‹_›

-- 224
example : ∀ {q Q i d : ℕ}, q < Q → i < d → q * d + i < Q * d := by
  intros
  exact Nat.mul_add_lt_mul ‹_› ‹_›

-- 225
example : ∀ {B k stride b j : ℕ}, b < B → k ≤ stride → j < k → b * stride + j < B * stride := by
  intros
  exact Nat.mul_add_lt_mul ‹_› (by omega)

-- 232
example : ∀ {t Z : ℕ} (a : Fin t) (j : Fin Z), ↑a * Z + ↑j < t * Z := by
  intros
  exact Nat.mul_add_lt_mul (Fin.isLt _) (Fin.isLt _)

/-! ### `Nat.mul_add_mul_mul_le_two_mul_mul` -/

-- 153
example : ∀ (k τ n : ℕ), k ^ 2 ≤ τ → n * τ + k * (k * n) ≤ 2 * n * τ := by
  intros
  exact Nat.mul_add_mul_mul_le_two_mul_mul ‹_› _

/-! ### `Nat.mul_add_one_pos` -/

-- 204
example : ∀ {k n : ℕ}, 1 ≤ k → 0 < k * ((2 * n).log2 + 1) := by
  intros
  exact Nat.mul_add_one_pos ‹_› _

/-! ### `Nat.mul_add_two_mul_le` -/

-- 283
example : ∀ {h u L : ℕ}, (L + 1) * u = h → ∀ (a : Fin L), ↑a * u + 2 * u ≤ h := by
  intros
  exact (Nat.mul_add_two_mul_le (Fin.isLt _)).trans_eq ‹_›

/-! ### `Nat.mul_le_mul_comm` -/

-- 35
example : ∀ {h α : ℕ}, 5 ≤ α → 5 * h ≤ h * α := by
  intros
  exact Nat.mul_le_mul_comm ‹_› _

/-! ### `Nat.mul_mul_sub` -/

-- 34
example : ∀ {h α : ℕ}, α * (16 * h - 32) = 16 * (h * α) - 32 * α := by
  intros
  exact Nat.mul_mul_sub _ _ _ _

/-! ### `Nat.mul_pow_le_pow_add` -/

-- 12
example : ∀ {u : ℕ}, 2000 ≤ u → (∀ (a : ℕ), u ^ (a + 1) = u * u ^ a) → ∀ (a : ℕ), 2000 * u ^ a ≤ u ^ (a + 1) := by
  intros
  exact Nat.mul_pow_le_pow_add (k := 1) (by omega) one_ne_zero _

-- 50
example : ∀ {X : ℕ}, 10 ≤ X → 10 * X ^ 2 ≤ X ^ 3 := by
  intros
  exact Nat.mul_pow_le_pow_add (k := 1) (by omega) one_ne_zero _

-- 51
example : ∀ {X : ℕ}, 10 ≤ X → 10 * X ≤ X ^ 2 := by
  intros
  simpa using Nat.mul_pow_le_pow_add (k := 1) ‹_› one_ne_zero 1

-- 114
example : ∀ {H : ℕ} (B₀ Z c n₀ : ℕ) (F : Type) (x6 : Field F) (G : (S : ℕ) → MvPolynomial (Fin S × Fin S) F) (v a m : ℕ) (Mat : Fin m × Fin m → MvPolynomial (Fin (v ^ (H - 32) + 1) × Option Bool) F), Z + n₀ + 2 ^ (c + H + 8) + 100 ≤ v → 1 ≤ 2 ^ (c + H + 8) → 5 * v ^ a ≤ v ^ (a + 5) := by
  intros
  exact Nat.mul_pow_le_pow_add (by omega) (by omega) _

/-! ### `Nat.mul_pow_mono` -/

-- 220
example : ∀ {C C' a : ℕ}, C ≤ C' → 1 ≤ a → C * a ^ C ≤ C' * a ^ C' := by
  intros
  exact Nat.mul_pow_mono ‹_› ‹_› ‹_›

/-! ### `Nat.natCast_factorial_ne_zero` -/

-- 4
example : ∀ (n : ℕ), ↑n.factorial ≠ (0 : ℚ) := by
  intros
  exact Nat.natCast_factorial_ne_zero _

-- 184
example : ∀ (p : ℕ × ℕ), ↑p.1.factorial ≠ (0 : ℚ) := by
  intros
  exact Nat.natCast_factorial_ne_zero _

-- 185
example : ∀ (p : ℕ × ℕ), ↑p.2.factorial ≠ (0 : ℚ) := by
  intros
  exact Nat.natCast_factorial_ne_zero _

/-! ### `Nat.natCast_factorial_pos` -/

-- 54
example : ∀ (j : ℕ), (0 : ℝ) < ↑j.factorial := by
  intros
  exact Nat.natCast_factorial_pos _

/-! ### `Nat.natCast_le_natCast_mul_natCast` -/

-- 117
example : ∀ {k : ℕ} (A : Finset (Fin k)), k ≤ (3 : ℕ) * A.card → ↑k ≤ (3 : ℝ) * ↑A.card := by
  intros
  exact_mod_cast Nat.natCast_le_natCast_mul_natCast (R := ℝ) ‹_›

-- 154
example : ∀ {g P U : ℕ}, U ≤ g * P → ↑U ≤ HMul.hMul (α := ℝ) ↑g ↑P := by
  intros
  exact_mod_cast Nat.natCast_le_natCast_mul_natCast (R := ℝ) ‹_›

/-! ### `Nat.natCast_lt_two_pow` -/

-- 23
example : ∀ (K : ℕ), ↑K ≤ HPow.hPow (β := ℝ) (2 : ℝ) ↑K := by
  intros
  exact_mod_cast (Nat.natCast_lt_two_pow (R := ℝ) _).le

-- 79
example : ∀ {k : ℕ}, ↑k ≤ HPow.hPow (β := ℝ) (2 : ℝ) ↑k := by
  intros
  exact_mod_cast (Nat.natCast_lt_two_pow (R := ℝ) _).le

/-! ### `Nat.natCast_mul_natCast_mono` -/

-- 116
example : ∀ {k : ℕ} (A : Finset (Fin k)), (3 : ℕ) * A.card ≤ (2 : ℕ) * k → (3 : ℝ) * ↑A.card ≤ (2 : ℝ) * ↑k := by
  intros
  exact_mod_cast Nat.natCast_mul_natCast_mono (R := ℝ) ‹_›

/-! ### `Nat.natCast_pow_le_natCast` -/

-- 310
example : ∀ (K m : ℕ), K ^ 9 ≤ m → HPow.hPow (α := ℝ) (↑K) 9 ≤ ↑m := by
  intros
  exact Nat.natCast_pow_le_natCast ‹_›

/-! ### `Nat.natCast_sub_natCast_nonneg` -/

-- 70
example : ∀ (k : ℕ), (3 : ℕ) ≤ k → (0 : ℝ) ≤ ↑k - (3 : ℝ) := by
  intros
  rename_i k h; simpa using Nat.natCast_sub_natCast_nonneg (K := ℝ) h

/-! ### `Nat.pos_and_pos_of_lt_div` -/

-- 205
example : ∀ {r : ℕ × ℕ} {e : ℝ}, e ≤ ↑r.1 / ↑r.2 → 0 < e → 0 < r.1 ∧ 0 < r.2 := by
  intros
  exact Nat.pos_and_pos_of_lt_div (lt_of_lt_of_le ‹_› ‹_›)

/-! ### `Nat.pos_of_pos_of_pow_le` -/

-- 58
example : ∀ (k τ : ℕ), 1 ≤ k → k ^ 2 ≤ τ → 1 ≤ τ := by
  intros
  exact Nat.pos_of_pos_of_pow_le (k := 2) (by assumption) ‹_›

-- 87
example : ∀ (m a : ℕ), 2 ^ a ≤ m → 1 ≤ m := by
  intros
  exact Nat.pos_of_pos_of_pow_le two_pos ‹_›

/-! ### `Nat.pow_add_pow_lt_pow` -/

-- 238
example : ∀ {ma mb m : ℕ}, ma < m → mb < m → 3 ^ ma + 3 ^ mb < 3 ^ m := by
  intros
  exact Nat.pow_add_pow_lt_pow (by omega) ‹_› ‹_›

/-! ### `Nat.pow_le_mul` -/

-- 288
example : ∀ {K k m : ℕ}, 2 ≤ K → 1 ≤ k → K ^ 9 ≤ m → K ^ 3 ≤ k * m := by
  intros
  exact Nat.pow_le_mul (by omega) (by omega) (by omega : 3 ≤ 9) ‹_›

/-! ### `Nat.pow_le_two_pow_mul` -/

-- 161
example : ∀ (X e : ℕ), X ^ e ≤ 2 ^ (X * e) := by
  intros
  exact Nat.pow_le_two_pow_mul _ _

-- 187
example : ∀ {lam : ℕ}, lam ^ 2 ≤ 2 ^ (2 * lam) := by
  intros
  exact (Nat.pow_le_two_pow_mul _ 2).trans_eq (by rw [mul_comm])

/-! ### `Nat.pow_le_two_pow_mul_size` -/

-- 52
example : ∀ (d R : ℕ), d ^ R ≤ 2 ^ (R * d.size) := by
  intros
  exact Nat.pow_le_two_pow_mul_size _ _

/-! ### `Nat.size_le_mul_size` -/

-- 93
example : ∀ {K n C₀ : ℕ}, n < K ^ (17 * C₀) → n.size ≤ 17 * C₀ * K.size := by
  intros
  exact Nat.size_le_mul_size ‹_›

/-! ### `Nat.size_le_self` -/

-- 3
example : ∀ (n : ℕ), n.size ≤ n := by
  intros
  exact Nat.size_le_self _

-- 211
example : ∀ {l : ℕ × Bool} {n : ℕ}, l.1 < n → l.1.size ≤ n := by
  intros
  exact (Nat.size_le_self _).trans (le_of_lt ‹_›)

/-! ### `Nat.size_le_two_mul_sqrt_add_two` -/

-- 85
example : ∀ {n : ℕ}, n.size ≤ 2 * n.sqrt + 2 := by
  intros
  exact Nat.size_le_two_mul_sqrt_add_two _

-- 202
example : ∀ (n : ℕ), n.size ≤ 2 * n.sqrt + 2 := by
  intros
  exact Nat.size_le_two_mul_sqrt_add_two _

/-! ### `Nat.size_mul_le` -/

-- 19
example : ∀ (a b : ℕ), (a * b).size ≤ a.size + b.size := by
  intros
  exact Nat.size_mul_le _ _

-- 131
example : ∀ (k b : ℕ), (2 ^ k * b).size ≤ (2 ^ k).size + b.size := by
  intros
  exact Nat.size_mul_le _ _

/-! ### `Nat.size_pow_le_mul_size` -/

-- 262
example : ∀ (D N : ℕ), (D ^ 2 * N ^ 2).size ≤ 2 * D.size + 2 * N.size + 1 := by
  intros
  rename_i D N; exact (Nat.size_mul_le _ _).trans ((add_le_add (Nat.size_pow_le_mul_size two_ne_zero D) (Nat.size_pow_le_mul_size two_ne_zero N)).trans (Nat.le_succ _))

/-! ### `Nat.size_two_pow_mul_le` -/

-- 290
example : ∀ (a : ℕ), (8 * a).size ≤ a.size + 3 := by
  intros
  exact Nat.size_two_pow_mul_le 3 _

/-! ### `Nat.sub_add_one_eq_of_sub_add_one_eq` -/

-- 298
example : ∀ {l j : ℕ} (k : ℕ), l - (j + 1) = k → j < l → l - (k + 1) = j := by
  intros
  exact Nat.sub_add_one_eq_of_sub_add_one_eq ‹_› ‹_›

-- 299
example : ∀ {l j : ℕ}, j < l → l - (l - (j + 1) + 1) = j := by
  intros
  exact Nat.sub_add_one_eq_of_sub_add_one_eq ‹_› rfl

/-! ### `Nat.sub_add_one_eq_of_sub_eq_add_one` -/

-- 297
example : ∀ {l j : ℕ} (k : ℕ), l - j = k + 1 → j < l → l - (j + 1) = k := by
  intros
  exact Nat.sub_add_one_eq_of_sub_eq_add_one ‹_›

/-! ### `Nat.sub_eq_sub_succ_add_one` -/

-- 300
example : ∀ {l j : ℕ}, j < l → l - j = l - (j + 1) + 1 := by
  intros
  exact Nat.sub_eq_sub_succ_add_one ‹_›

/-! ### `Nat.sub_lt_of_pos_of_pos_of_le` -/

-- 210
example : ∀ {α : Type u_1} {k j : ℕ} {H : Finset α}, H.card < j → 0 < H.card → j ≤ k → j - H.card < k := by
  intros
  exact Nat.sub_lt_of_pos_of_pos_of_le ‹_› (by omega) ‹_›

/-! ### `Nat.two_mul_le_two_pow` -/

-- 181
example : ∀ {lam : ℕ}, 1 ≤ lam → 2 * lam ≤ 2 ^ lam := by
  intros
  exact Nat.two_mul_le_two_pow _

/-! ### `Nat.two_mul_mul_sub_one_div_two` -/

-- 89
example : ∀ (n : ℕ), 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  intros
  exact Nat.two_mul_mul_sub_one_div_two _

/-! ### `Nat.two_mul_sum_Icc_one_id` -/

-- 292
example : ∀ (E : ℕ), E * (E + 1) ≤ 2 * ∑ v ∈ Finset.Icc 1 E, v := by
  intros
  exact (Nat.two_mul_sum_Icc_one_id _).ge

/-! ### `Nat.two_pow_size_le_two_mul` -/

-- 122
example : ∀ {n : ℕ}, 1 ≤ n → 2 ^ n.size ≤ 2 * n := by
  intros
  exact Nat.two_pow_size_le_two_mul (by omega)

/-! ### `Nat.two_pow_size_sub_one_le` -/

-- 121
example : ∀ {n : ℕ}, 0 < n.size → 2 ^ (n.size - 1) ≤ n := by
  intros
  exact Nat.two_pow_size_sub_one_le (Nat.size_pos.1 ‹_›).ne'

/-! ### `Option.map_snd_eq_some_iff` -/

-- 233
example : ∀ {α : Type u_2} (value : Option (α × List Bool)) (tail : List Bool), Option.map Prod.snd value = some tail ↔ ∃ x, value = some (x, tail) := by
  intros
  exact Option.map_snd_eq_some_iff

/-! ### `PNat.natCast_sub_one` -/

-- 312
example : ∀ (n : ℕ+), ↑↑n - (1 : ℤ) = ↑(↑n - (1 : ℕ)) := by
  intros
  exact PNat.natCast_sub_one _

/-! ### `Polynomial.eq_C_coeff_zero_add_X_mul_divX` -/

-- 278
example : ∀ (q : Polynomial (ZMod 2)), q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
  intros
  exact Polynomial.eq_C_coeff_zero_add_X_mul_divX _

/-! ### `Rat.le_of_ratCast_lt_min_ratCast` -/

-- 168
example : ∀ (ε : ℝ) (q : ℚ), ↑q < min ε 1 → q ≤ 1 := by
  intros
  exact Rat.le_of_ratCast_lt_min_ratCast (by exact_mod_cast ‹_›)

/-! ### `Rat.natCast_natAbs_num_div_natCast_den` -/

-- 244
example : ∀ (σ : ℚ), 0 < σ → 0 < σ.num.natAbs ∧ HDiv.hDiv (α := ℝ) ↑σ.num.natAbs ↑σ.den = ↑σ := by
  intros
  exact ⟨Int.natAbs_pos.2 (Rat.num_pos.2 ‹_›).ne', Rat.natCast_natAbs_num_div_natCast_den (le_of_lt ‹_›)⟩

/-! ### `Real.exists_add_two_pow_le_mul_two_rpow` -/

-- 217
example : ∀ (k : ℕ) {ε : ℝ}, (0 : ℝ) < ε → ∃ (C : ℕ), ∀ (n : ℕ), (↑n + (2 : ℝ)) ^ k ≤ ↑C * (2 : ℝ) ^ (ε * ↑n) := by
  intros
  exact Real.exists_add_two_pow_le_mul_two_rpow _ ‹_›

/-! ### `Real.exp_one_le_three` -/

-- 199
example : Real.exp 1 ≤ 3 := by
  intros
  exact Real.exp_one_le_three

/-! ### `Real.logb_self_pow` -/

-- 207
example : Real.logb 2 128 = 7 := by
  intros
  exact (by norm_num : (128 : ℝ) = 2 ^ 7) ▸ Real.logb_self_pow one_lt_two 7

/-! ### `Real.logb_two_natCast_add_two_pow_le` -/

-- 124
example : ∀ {c m : ℕ}, 1 ≤ m → Real.logb 2 (↑m + 2) ^ (c + 1) ≤ ↑(3 * (c + 1).factorial * 2 ^ (c + 1)) * ↑m := by
  intros
  exact Real.logb_two_natCast_add_two_pow_le (by omega) _

/-! ### `Real.logb_two_rpow_div_le` -/

-- 320
example : ∀ {p q b s n : ℕ}, 0 < q → p * (n.log2.log2 + 2) ≤ q * (s + b) → Real.logb 2 (↑n + 2) ^ HDiv.hDiv (α := ℝ) ↑p ↑q ≤ 2 ^ (s + b) := by
  intros
  exact Real.logb_two_rpow_div_le ‹_› ‹_›

/-! ### `Real.logb_two_two_mul_natCast_le` -/

-- 33
example : ∀ {lam : ℕ}, 1 ≤ lam → Real.logb 2 (2 * ↑lam) ≤ ↑lam := by
  intros
  exact Real.logb_two_two_mul_natCast_le _

/-! ### `Real.natCast_clog_two_ceil_lt` -/

-- 327
example : ∀ {x : ℚ}, 1 ≤ x → ↑(Nat.clog 2 ⌈x⌉₊) < Real.logb 2 ↑x + 1 := by
  intros
  rename_i x h; have h1 := Real.natCast_clog_two_ceil_lt (x := x) (by exact_mod_cast h); rwa [← Int.ceil_toNat, Rat.ceil_cast, Int.ceil_toNat] at h1

/-! ### `Real.natCast_le_logb` -/

-- 17
example : ∀ (n : ℕ), 2 ≤ Real.logb 2 (↑n + 4) := by
  intros
  refine le_trans (by norm_num) (Real.natCast_le_logb (n := 2) one_lt_two ?_); norm_num; try (first | linarith | exact_mod_cast ‹_› | positivity)

-- 30
example : ∀ (K : ℕ), 2 ≤ K → 1 ≤ Real.logb 2 ↑K := by
  intros
  refine le_trans (by norm_num) (Real.natCast_le_logb (n := 1) one_lt_two ?_); norm_num; try (first | linarith | exact_mod_cast ‹_› | positivity)

-- 31
example : ∀ {n : ℕ}, 1 ≤ Real.logb 2 (↑n + 2) := by
  intros
  refine le_trans (by norm_num) (Real.natCast_le_logb (n := 1) one_lt_two ?_); norm_num; try (first | linarith | exact_mod_cast ‹_› | positivity)

-- 37
example : ∀ (m : ℕ), 1 ≤ Real.logb 2 (↑m + 2) := by
  intros
  refine le_trans (by norm_num) (Real.natCast_le_logb (n := 1) one_lt_two ?_); norm_num; try (first | linarith | exact_mod_cast ‹_› | positivity)

-- 57
example : ∀ (n : ℕ), 1 ≤ Real.logb 2 (Real.logb 2 (↑n + 4)) := by
  intros
  refine le_trans (by norm_num) (Real.natCast_le_logb (n := 1) one_lt_two (le_trans (by norm_num) (Real.natCast_le_logb (n := 2) one_lt_two ?_))); norm_num

-- 329
example : ∀ {x : ℝ}, 128 ≤ x → 7 ≤ Real.logb 2 x := by
  intros
  refine le_trans (by norm_num) (Real.natCast_le_logb (n := 7) one_lt_two ?_); norm_num; try (first | linarith | exact_mod_cast ‹_› | positivity)

/-! ### `Real.natCast_le_logb_two_natCast_mul_natCast` -/

-- 306
example : ∀ {K k m : ℕ}, 2 ≤ K → 1 ≤ k → K ^ 9 ≤ m → 9 ≤ Real.logb 2 (↑k * ↑m) := by
  intros
  exact_mod_cast Real.natCast_le_logb_two_natCast_mul_natCast (e := 9) ‹_› ‹_› ‹_›

/-! ### `Real.natCast_size_le_two_mul_logb_two_natCast` -/

-- 127
example : ∀ (K : ℕ), 2 ≤ K → ↑K.size ≤ 2 * Real.logb 2 ↑K := by
  intros
  exact Real.natCast_size_le_two_mul_logb_two_natCast ‹_›

/-! ### `Real.natCast_size_pow_le` -/

-- 334
example : ∀ {d : ℕ}, ↑(3 ^ d).size ≤ ↑d * Real.logb 2 3 + 1 := by
  intros
  exact_mod_cast Real.natCast_size_pow_le (b := 3) (by norm_num) _

/-! ### `Real.one_div_two_lt_log_two` -/

-- 39
example : 1 / 2 < Real.log 2 := by
  intros
  exact Real.one_div_two_lt_log_two

-- 53
example : 1 / 2 ≤ Real.log 2 := by
  intros
  exact Real.one_div_two_lt_log_two.le

/-! ### `Real.rpow_mul_rpow` -/

-- 166
example : ∀ {δ' : ℝ} (m : ℕ), (2 : ℝ) ^ ((3 / 4 : ℝ) * δ' * ↑m) * (2 : ℝ) ^ (δ' * ↑m / (4 : ℝ)) = (2 : ℝ) ^ (δ' * ↑m) := by
  intros
  exact Real.rpow_mul_rpow two_pos (by ring)

-- 178
example : ∀ (δ : ℝ) (n : ℕ) (E : ℝ), E = 2 ^ (δ / 2 * ↑n) → E * E = 2 ^ (δ * ↑n) := by
  intros
  subst_vars; exact Real.rpow_mul_rpow two_pos (by ring)

/-! ### `Real.rpow_mul_rpow_le_rpow` -/

-- 215
example : ∀ {δ : ℝ} (n : ℕ) (E : ℝ), 0 ≤ δ * ↑n → E = 2 ^ (δ / 3 * ↑n) → E * E ≤ 2 ^ (δ * ↑n) := by
  intros
  subst_vars; exact Real.rpow_mul_rpow_le_rpow one_le_two (by linarith)

/-! ### `Real.rpow_one_div_natCast_pow` -/

-- 307
example : ∀ (m d : ℕ), (1 : ℕ) ≤ d → HPow.hPow (α := ℝ) (↑m) ((1 : ℝ) / ((9 : ℝ) * ↑d)) ^ ((9 : ℕ) * d) = ↑m := by
  intros
  exact_mod_cast Real.rpow_one_div_natCast_pow (Nat.cast_nonneg _) (n := 9 * _) (by omega)

/-! ### `Real.sq_pi_div_six_sub_one_div_natCast_le` -/

-- 293
example : ∀ {K : ℕ}, OfNat.ofNat 1 ≤ K → Real.pi ^ OfNat.ofNat 2 / OfNat.ofNat 6 - OfNat.ofNat 1 / K.cast ≤ ∑ k ∈ Finset.Ioc (OfNat.ofNat 0) K, OfNat.ofNat 1 / k.cast ^ OfNat.ofNat 2 := by
  intros
  exact Real.sq_pi_div_six_sub_one_div_natCast_le ‹_›

/-! ### `Real.sum_Ioc_zero_one_div_sq_natCast_le` -/

-- 294
example : ∀ {K : ℕ}, ∑ k ∈ Finset.Ioc (OfNat.ofNat 0) K, OfNat.ofNat 1 / k.cast ^ OfNat.ofNat 2 ≤ Real.pi ^ OfNat.ofNat 2 / OfNat.ofNat 6 := by
  intros
  exact Real.sum_Ioc_zero_one_div_sq_natCast_le _

/-! ### `Real.sum_range_add_one_natCast_choose_le` -/

-- 144
example : ∀ {N k : ℕ}, (1 : ℕ) ≤ k → k ≤ N → ∑ ν ∈ Finset.range (k + (1 : ℕ)), ↑(N.choose ν) ≤ ((3 : ℝ) * ↑N / ↑k) ^ k := by
  intros
  exact Real.sum_range_add_one_natCast_choose_le ‹_› ‹_›

/-! ### `Real.tendsto_logb_natCast_atTop_atTop` -/

-- 118
example : Filter.Tendsto (fun (m : ℕ) => Real.logb 2 ↑m) Filter.atTop Filter.atTop := by
  intros
  exact Real.tendsto_logb_natCast_atTop_atTop one_lt_two

/-! ### `ZMod.card_eq_pow_of_linearEquiv` -/

-- 219
example : ∀ {F : Type} [x1 : Field F] [x2 : Fintype F] [x3 : Algebra (ZMod 2) F] {s : ℕ} (bits : F ≃ₗ[ZMod 2] Fin s → ZMod 2), Fintype.card F = 2 ^ s := by
  intros
  exact ZMod.card_eq_pow_of_linearEquiv ‹_›

/-! ### `ZMod.ne_one_iff` -/

-- 236
example : ∀ (a : ZMod 2), a ≠ 1 ↔ a = 0 := by
  intros
  exact ZMod.ne_one_iff _

/-! ### `abs_ite_one_zero_le` -/

-- 135
example : ∀ (q : Prop) [x1 : Decidable q], |if q then (1 : ℤ) else (0 : ℤ)| ≤ (1 : ℤ) := by
  intros
  exact abs_ite_one_zero_le _

/-! ### `div_add_one_pos` -/

-- 49
example : ∀ {κ : Type} [x1 : Fintype κ] (δ : ℝ), let ε := δ / (↑(Fintype.card κ) + 1); 0 < δ → 0 < ε := by
  intros
  exact div_add_one_pos (Nat.cast_nonneg _) ‹_›

/-! ### `div_mul_le_one_div` -/

-- 18
example : ∀ (δ : ℝ) (M : ℕ), δ ≤ (1 : ℝ) → (1 : ℝ) ≤ ↑M → δ / ((3 : ℝ) * ↑M) ≤ (1 / 3 : ℝ) := by
  intros
  exact div_mul_le_one_div ‹_› (by norm_num) ‹_›

/-! ### `eq_zero_of_eq_neg` -/

-- 243
example : ∀ (K : Type u_1) [x1 : Field K] {x : K}, x = -x → (2 : K) ≠ (0 : K) → x = (0 : K) := by
  intros
  exact eq_zero_of_eq_neg ‹_› ‹_›

/-! ### `isJacobsonRing_int` -/

-- 264
example : IsJacobsonRing ℤ := by
  intros
  exact isJacobsonRing_int

/-! ### `le_left_of_lt_min` -/

-- 169
example : ∀ (ε : ℝ) (q : ℚ), ↑q < min ε 1 → ↑q ≤ ε := by
  intros
  exact le_left_of_lt_min ‹_›

/-! ### `le_of_max_max_le` -/

-- 281
example : ∀ (N₁ N₂ N₃ k : ℕ), k ≥ max N₁ (max N₂ N₃) → N₂ ≤ k := by
  intros
  exact le_of_max_max_le ‹_›

/-! ### `mul_add_one_mul` -/

-- 151
example : ∀ (q T m Y : ℕ), Y = q * (m + 1) ^ q → q * (T + 1) * (m + 1) ^ q = T * Y + Y := by
  intros
  subst_vars; exact mul_add_one_mul _ _ _

/-! ### `mul_div_add_one_le` -/

-- 112
example : ∀ {κ : Type} [x1 : Fintype κ] (δ : ℝ), let ε := δ / (↑(Fintype.card κ) + 1); ε = δ / (↑(Fintype.card κ) + 1) → 0 < δ → ↑(Fintype.card κ) * ε ≤ δ := by
  intros
  exact mul_div_add_one_le (Nat.cast_nonneg _) (le_of_lt ‹_›)

/-! ### `mul_mul_pow_pow` -/

-- 341
example : ∀ (U V X d : ℕ), U * (V * X ^ 6) ^ d = U * V ^ d * X ^ (6 * d) := by
  intros
  exact mul_mul_pow_pow _ _ _ _ _

/-! ### `mul_natCast_nonneg` -/

-- 38
example : ∀ {δ' : ℝ} {g : ℕ}, 0 < δ' → 0 ≤ δ' * ↑g := by
  intros
  exact mul_natCast_nonneg (by positivity) _

-- 177
example : ∀ (δ : ℝ) (n : ℕ), 0 < δ → 0 ≤ δ * ↑n := by
  intros
  exact mul_natCast_nonneg (by positivity) _

-- 213
example : ∀ {δ : ℝ} (n : ℕ), 0 < δ → 0 ≤ δ * ↑n := by
  intros
  exact mul_natCast_nonneg (by positivity) _

/-! ### `mul_pow_pos` -/

-- 72
example : ∀ {lam : ℕ}, (1 : ℕ) ≤ lam → (0 : ℝ) < (2 : ℝ) * ↑lam := by
  intros
  rename_i n h; simpa using mul_pow_pos (two_pos (α := ℝ)) (Nat.cast_pos.2 h) 1

-- 176
example : ∀ (K : ℕ), 2 ≤ K → 0 < 3 * K ^ 8 := by
  intros
  exact mul_pow_pos (by omega) (by omega) _

-- 193
example : ∀ (Mc K : ℕ), 2 ≤ K → 0 < 3 * K ^ 8 := by
  intros
  exact mul_pow_pos (by omega) (by omega) _

-- 196
example : ∀ {g lam : ℕ} (P : ℕ), 1 ≤ g → P = g ^ 3 * lam → 1 ≤ lam → 1 ≤ P := by
  intros
  subst_vars; rename_i g l hg hl; rw [mul_comm]; exact mul_pow_pos (R := ℕ) hl hg 3

-- 221
example : ∀ (nb : ℕ), (1 : ℕ) ≤ nb → (0 : ℚ) < (15 : ℚ) * ↑nb := by
  intros
  rename_i n h; simpa using mul_pow_pos (by norm_num : (0 : ℚ) < 15) (Nat.cast_pos.2 h) 1

-- 267
example : ∀ (n : ℕ), n ≠ (0 : ℕ) → (0 : ℝ) < (2 : ℝ) * ↑n ^ (3 : ℕ) := by
  intros
  exact mul_pow_pos two_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero ‹_›)) _

/-! ### `mul_sq_add_sq_nonneg` -/

-- 280
example : ∀ {p q : ℝ}, let ρ := 2 * (p ^ 2 + q ^ 2); 0 ≤ ρ := by
  intros
  exact mul_sq_add_sq_nonneg zero_le_two _ _

/-! ### `natCast_add_pos` -/

-- 340
example : ∀ (n : ℕ), (0 : ℝ) < ↑n + (4 : ℝ) := by
  intros
  exact natCast_add_pos (by norm_num) _

/-! ### `neg_sub_add` -/

-- 315
example : ∀ {b : List ℕ} (s : ℤ) (i : ℕ), -s - ↑i + ↑b.sum = ↑b.sum - s - ↑i := by
  intros
  exact neg_sub_add _ _ _

/-! ### `nonneg_of_one_div_le` -/

-- 123
example : ∀ {c m : ℕ} {r : ℝ}, 1 ≤ Real.logb 2 (↑m + 2) → 1 / (↑c * Real.logb 2 (↑m + 2) ^ c) ≤ r → 1 ≤ c → 0 ≤ r := by
  intros
  rename_i h _; exact nonneg_of_one_div_le (by positivity) h

/-! ### `one_add_mul_natCast_pos` -/

-- 69
example : ∀ (k B : ℕ), (0 : ℝ) ≤ ↑k - (3 : ℝ) → (0 : ℝ) < (1 : ℝ) + (↑k - (3 : ℝ)) * ↑B := by
  intros
  exact one_add_mul_natCast_pos ‹_› _

/-! ### `one_div_mul_le` -/

-- 216
example : ∀ (n s : ℕ), ↑n ≤ (2 : ℝ) ^ s * ↑(n / (2 : ℕ) ^ s + (1 : ℕ)) → (1 : ℝ) / (2 : ℝ) ^ s * ↑n ≤ ↑(n / (2 : ℕ) ^ s + (1 : ℕ)) := by
  intros
  exact one_div_mul_le (by positivity) ‹_›

/-! ### `one_div_pow_add_one` -/

-- 173
example : ∀ (l : ℕ), (1 : ℝ) / (2 : ℝ) ^ (l + (1 : ℕ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ l := by
  intros
  exact one_div_pow_add_one _ _

/-! ### `pow_pos_of_pos_of_le` -/

-- 190
example : ∀ (K C₀ : ℕ), 1 ≤ Real.logb 2 ↑K → 0 < Real.logb 2 ↑K ^ C₀ := by
  intros
  exact pow_pos_of_pos_of_le one_pos ‹_› _

-- 305
example : ∀ (ρ : ℝ) (l : ℕ), 1 / 2 ≤ ρ → 0 < ρ ^ l := by
  intros
  exact pow_pos_of_pos_of_le one_half_pos ‹_› _

/-! ### `sub_add_sub_add` -/

-- 314
example : ∀ {a b : List ℕ} (s : ℤ) (i : ℕ), s - (↑(a.sum + b.sum) - ↑i) + ↑a.sum = s - ↑b.sum + ↑i := by
  intros
  push_cast; exact sub_add_sub_add _ _ _ _

/-! ### `sub_ne_sub_left` -/

-- 277
example : ∀ {h : ℕ} (i a b : Fin h) [x4 : NeZero h], ¬a = b → a - i ≠ b - i := by
  intros
  exact sub_ne_sub_left ‹_› _

/-! ### `Real.log_two_pos` -/

-- 8
example : 0 < Real.log 2 := by
  intros
  exact Real.log_two_pos

-- 208
example : 0.6931471803 < Real.log 2 → 0 < Real.log 2 := by
  intros
  exact Real.log_two_pos

/-! ### `two_pow_pos` -/

-- 63
example : ∀ {s : ℕ}, (0 : ℝ) < (2 : ℝ) ^ s := by
  intros
  exact two_pow_pos _

/-! ### `Fin.isLt` (Mathlib) -/

-- 284
example : ∀ {Inp : Type} {D D' : ℕ} (hD : D ≤ D') (fn : ℕ → Inp → Fin D), let cast : Fin D → Fin D' := fun a => ⟨↑a, lt_of_lt_of_le a.isLt hD⟩; ∀ (j : ℕ) (x : Inp), ↑(cast (fn j x)) < D := by
  intros
  rename_i fn _ j x; exact (fn j x).isLt

/-! ### `Finset.mem_filter` (Mathlib) -/

-- 91
example : ∀ {E v k : ℕ} (π : E.Partition), Membership.mem (γ := Finset E.Partition) {π | k ≤ Multiset.count v π.parts} π → Multiset.replicate k v ≤ π.parts := by
  intros
  rename_i h; have h1 := (Finset.mem_filter.1 h).2; exact Multiset.le_count_iff_replicate_le.1 h1

-- 275
example : ∀ {E x : ℕ} (x' : Fin E), Membership.mem (γ := Finset (Fin E)) {x' | ↑x' < x} x' → ↑x' < x := by
  intros
  rename_i h; have h1 := (Finset.mem_filter.1 h).2; exact h1

-- 289
example : ∀ {h : ℕ} (t : ℕ → ℤ) ⦃j : ℕ⦄, j ∈ ↑({i ∈ Finset.range (2 * h + 1) | 0 ≤ t i}) → 0 ≤ t j := by
  intros
  rename_i h; have h1 := (Finset.mem_filter.1 h).2; exact h1

/-! ### `Int.natAbs_of_nonneg` (Mathlib) -/

-- 337
example : ∀ (z w : ℤ), ¬w < 0 → ↑w.natAbs = w := by
  intros
  exact Int.natAbs_of_nonneg (not_lt.1 ‹_›)

/-! ### `Int.ofNat_natAbs_of_nonpos` (Mathlib) -/

-- 338
example : ∀ (z w : ℤ), w < 0 → ↑w.natAbs = -w := by
  intros
  exact Int.ofNat_natAbs_of_nonpos (le_of_lt ‹_›)

/-! ### `List.eq_of_mem_singleton` (Mathlib) -/

-- 291
example : ∀ {e : ℕ}, ∀ x ∈ [e], x = e := by
  intros
  exact List.eq_of_mem_singleton ‹_›

/-! ### `List.length_product` (Mathlib) -/

-- 240
example : ∀ {A : Type u_6} {B : Type u_7} (xs : List A) (ys : List B), (xs.product ys).length = xs.length * ys.length := by
  intros
  exact List.length_product _ _

/-! ### `Nat.cast_le` (Mathlib) -/

-- 59
example : ∀ (A1 A2 : ℕ), LE.le (α := ℝ) ↑A1 ↑(max A1 A2) := by
  intros
  exact Nat.cast_le.2 (le_max_left _ _)

-- 191
example : ∀ {C₁ : ℕ}, (3 : ℝ) * ↑C₁ ≤ ↑((3 : ℕ) * C₁ + (5 : ℕ)) := by
  intros
  exact_mod_cast (Nat.cast_le (α := ℝ)).2 (Nat.le_add_right _ _)

/-! ### `Nat.cast_ne_zero` (Mathlib) -/

-- 304
example : ∀ (K : ℕ), (0 : ℕ) < K → ↑K ≠ (0 : ℝ) := by
  intros
  exact Nat.cast_ne_zero.2 (by omega)

-- 308
example : ∀ (d : ℕ), (1 : ℕ) ≤ d → ↑d ≠ (0 : ℝ) := by
  intros
  exact Nat.cast_ne_zero.2 (by omega)

/-! ### `Nat.cast_pos` (Mathlib) -/

-- 6
example : ∀ {T : ℕ}, (2 : ℕ) ≤ T → (0 : ℝ) < ↑T := by
  intros
  exact Nat.cast_pos.2 (by omega)

-- 88
example : ∀ (n : ℕ), n ≠ (0 : ℕ) → (0 : ℝ) < ↑n := by
  intros
  exact Nat.cast_pos.2 (Nat.pos_of_ne_zero ‹_›)

-- 146
example : ∀ (nb v : ℕ), (2 : ℕ) ≤ nb → (0 : ℝ) < ↑nb := by
  intros
  exact Nat.cast_pos.2 (by omega)

-- 147
example : ∀ {nb : ℕ}, (2 : ℕ) ≤ nb → (0 : ℚ) < ↑nb := by
  intros
  exact Nat.cast_pos.2 (by omega)

-- 163
example : ∀ {e e'' : ℝ} (K₀ K : ℕ), (2 : ℕ) ≤ K → (0 : ℝ) < ↑K := by
  intros
  exact Nat.cast_pos.2 (by omega)

-- 222
example : ∀ (C₀ n Δ : ℕ), (2 : ℕ) ≤ Δ → (0 : ℝ) < ↑Δ := by
  intros
  exact Nat.cast_pos.2 (by omega)

-- 309
example : ∀ (K : ℕ), (2 : ℕ) ≤ K → (0 : ℝ) < ↑K := by
  intros
  exact Nat.cast_pos.2 (by omega)

/-! ### `Nat.clog_mono_right` (Mathlib) -/

-- 145
example : ∀ {Δ : ℕ}, 2 ≤ Δ → Nat.clog 2 (2 ^ 2) ≤ Nat.clog 2 (2 * Δ) := by
  intros
  exact Nat.clog_mono_right 2 (by omega)

/-! ### `Nat.floor_le` (Mathlib) -/

-- 71
example : ∀ (c : ℕ) (E : ℝ), 1 ≤ E → ↑⌊↑c * E⌋₊ ≤ ↑c * E := by
  intros
  exact Nat.floor_le (by positivity)

/-! ### `Nat.le_pow_clog` (Mathlib) -/

-- 140
example : ∀ (n : ℕ), n ≤ 2 ^ Nat.clog 2 n := by
  intros
  exact Nat.le_pow_clog one_lt_two _

/-! ### `Nat.le_self_pow` (Mathlib) -/

-- 13
example : ∀ {h : ℕ}, h ≤ h ^ 3 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 16
example : ∀ {X : ℕ}, X ≤ X ^ 2 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 41
example : ∀ (Λ : ℕ), Λ ≤ Λ ^ 3 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 61
example : ∀ (K : ℕ), K ≤ K ^ 8 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 90
example : ∀ (G0 : ℕ), G0 ≤ G0 ^ 9 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 95
example : ∀ (P : ℕ), P ≤ P ^ 2 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 96
example : ∀ (v : ℕ), v ≤ v ^ 1 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 99
example : ∀ (Y : ℕ), Y ≤ Y ^ 16 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 101
example : ∀ (k : ℕ), 1 ≤ k → k ≤ k ^ 2 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 138
example : ∀ {h : ℕ}, h + 2 ≤ (h + 2) ^ 4 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 148
example : ∀ {n : ℕ}, n + 2 ≤ (n + 2) ^ 3 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 218
example : ∀ {β : ℕ}, β + 3 ≤ (β + 3) ^ 2 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 321
example : ∀ {c : ℕ} (lam : ℕ), 8 ≤ c → 2 * lam ≤ (2 * lam) ^ c := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 323
example : ∀ (K : ℕ), 3 * K ^ 8 ≤ (3 * K ^ 8) ^ 2 := by
  intros
  exact Nat.le_self_pow (by omega) _

-- 335
example : ∀ {N : ℕ}, 1 ≤ N → N ≤ N ^ 2 := by
  intros
  exact Nat.le_self_pow (by omega) _

/-! ### `Nat.lt_mul_div_succ` (Mathlib) -/

-- 24
example : ∀ (n s : ℕ), n < 2 ^ s * (n / 2 ^ s + 1) := by
  intros
  exact Nat.lt_mul_div_succ _ (by positivity)

-- 126
example : ∀ (x : ℕ) {y : ℕ}, 0 < y → x ≤ y * (x / y + 1) := by
  intros
  exact (Nat.lt_mul_div_succ _ ‹_›).le

/-! ### `Nat.lt_size_self` (Mathlib) -/

-- 200
example : ∀ (n : ℕ), n + 1 ≤ 2 ^ n.size := by
  intros
  exact Nat.lt_size_self _

-- 201
example : ∀ {n : ℕ} (a : ℕ), a = 2 ^ n.size → n < a := by
  intros
  subst_vars; exact Nat.lt_size_self _

/-! ### `Nat.lt_sub_iff_add_lt` (Mathlib) -/

-- 274
example : ∀ {h p n j : ℕ}, p ≤ j → j + 2 ≤ p + n → p + n ≤ h → j < h - 1 := by
  intros
  exact Nat.lt_sub_iff_add_lt.2 (by omega)

/-! ### `Nat.lt_two_pow_self` (Mathlib) -/

-- 2
example : ∀ (β : ℕ), β + 1 ≤ 2 ^ β := by
  intros
  exact Nat.lt_two_pow_self

/-! ### `Nat.mul_le_mul_right` (Mathlib) -/

-- 158
example : ∀ {K lam : ℕ}, (K - 1) * lam ≤ K * lam := by
  intros
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-! ### `Nat.one_le_two_pow` (Mathlib) -/

-- 29
example : ∀ (a L : ℕ), L = 2 ^ a → 1 ≤ L := by
  intros
  exact Nat.one_le_two_pow.trans_eq (Eq.symm ‹_›)

/-! ### `Nat.pow_le_pow_left` (Mathlib) -/

-- 132
example : ∀ (c lam X Y : ℕ), 2 * lam ≤ X → Y = X ^ c → (2 * lam) ^ c ≤ Y := by
  intros
  subst_vars; exact Nat.pow_le_pow_left ‹_› _

-- 159
example : ∀ {g : ℕ}, 2 ≤ g → 4 ≤ g ^ 2 := by
  intros
  rename_i h; exact Nat.pow_le_pow_left h 2

/-! ### `Nat.pow_le_pow_right` (Mathlib) -/

-- 20
example : ∀ (P : ℕ), 1 ≤ P → P ^ 2 ≤ P ^ 3 := by
  intros
  exact Nat.pow_le_pow_right (by omega) (by omega)

-- 104
example : ∀ {Λ : ℕ}, 1 ≤ Λ → Λ ^ 2 ≤ Λ ^ 3 := by
  intros
  exact Nat.pow_le_pow_right (by omega) (by omega)

-- 109
example : ∀ {V : ℕ}, 1 ≤ V → V ^ 4 ≤ V ^ 5 := by
  intros
  exact Nat.pow_le_pow_right (by omega) (by omega)

-- 113
example : ∀ {h u α : ℕ}, 1 ≤ u → u ^ (h * α) ≤ u ^ (h * α + 1) := by
  intros
  exact Nat.pow_le_pow_right (by omega) (by omega)

-- 269
example : ∀ {X Lc : ℕ}, 1 ≤ X * Lc → (X * Lc) ^ 2 ≤ (X * Lc) ^ 3 := by
  intros
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### `Nat.pow_pos` (Mathlib) -/

-- 164
example : ∀ (K P : ℕ) (c : Fin (3 * K ^ 8) → Fin (3 * K ^ 8) → ℕ) (γ γ' : Fin K), 2 ≤ K → 0 < K ^ 6 := by
  intros
  exact Nat.pow_pos (by omega)

/-! ### `Nat.size_le_size` (Mathlib) -/

-- 203
example : ∀ {α : Type} {N : α → ℕ} {a : α}, ∀ y ∈ List.range (N a), y.size ≤ (N a).size := by
  intros
  exact Nat.size_le_size (List.mem_range.1 ‹_›).le

/-! ### `Nat.size_pos` (Mathlib) -/

-- 32
example : ∀ {m : ℕ}, 1 ≤ m → 1 ≤ m.size := by
  intros
  exact Nat.size_pos.2 ‹_›

/-! ### `Nat.sub_eq_zero_of_le` (Mathlib) -/

-- 139
example : ∀ n < 2, n - 1 = 0 := by
  intros
  exact Nat.sub_eq_zero_of_le (by omega)

/-! ### `Option.map_none` (Mathlib) -/

-- 332
example : ∀ {σ ρ : Type} {s₁ : σ → Option (σ × σ)} {s₂ : ρ → Option (ρ × ρ)} {f : σ → ρ} (x : σ), (∀ (x : σ), s₂ (f x) = Option.map (fun lh ↦ (f lh.1, f lh.2)) (s₁ x)) → s₁ x = none → s₂ (f x) = none := by
  intros
  simp_all

/-! ### `Option.map_some` (Mathlib) -/

-- 333
example : ∀ {σ ρ : Type} {s₁ : σ → Option (σ × σ)} {s₂ : ρ → Option (ρ × ρ)} {f : σ → ρ} (x : σ) (lh : σ × σ), s₁ x = some lh → (∀ (x : σ), s₂ (f x) = Option.map (fun lh ↦ (f lh.1, f lh.2)) (s₁ x)) → s₂ (f x) = some (f lh.1, f lh.2) := by
  intros
  simp_all

/-! ### `Rat.cast_le` (Mathlib) -/

-- 86
example : ∀ {ε : ℚ}, ε ≤ (1 : ℚ) → ↑ε ≤ (1 : ℝ) := by
  intros
  exact_mod_cast (Rat.cast_le (K := ℝ)).2 ‹_›

-- 336
example : ∀ {ε : ℚ}, ε ≤ (1 / 2 : ℚ) → ↑ε ≤ (1 / 2 : ℝ) := by
  intros
  rename_i h; simpa using (Rat.cast_le (K := ℝ)).2 h

/-! ### `Rat.cast_pos` (Mathlib) -/

-- 62
example : ∀ (q : ℚ), (0 : ℝ) < ↑q → (0 : ℚ) < q := by
  intros
  exact Rat.cast_pos.1 ‹_›

/-! ### `Real.exp_lt_one_iff` (Mathlib) -/

-- 295
example : ∀ {y : ℝ}, 0 < y → Real.exp (-y) < 1 := by
  intros
  exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ‹_›)

/-! ### `Real.le_sqrt_of_sq_le` (Mathlib) -/

-- 331
example : ∀ {x : ℝ}, 128 ≤ x → 11 ≤ √x := by
  intros
  exact Real.le_sqrt_of_sq_le (by linarith)

/-! ### `Real.log_le_sub_one_of_pos` (Mathlib) -/

-- 209
example : ∀ {y : ℝ}, 0 < y → Real.log (y / 2) ≤ y / 2 - 1 := by
  intros
  exact Real.log_le_sub_one_of_pos (half_pos ‹_›)

/-! ### `Real.logb_le_logb_of_le` (Mathlib) -/

-- 182
example : ∀ {lam : ℕ}, (0 : ℝ) < (2 : ℝ) * ↑lam → (2 : ℕ) * lam ≤ (2 : ℕ) ^ lam → Real.logb (2 : ℝ) ((2 : ℝ) * ↑lam) ≤ Real.logb (2 : ℝ) ((2 : ℝ) ^ lam) := by
  intros
  exact Real.logb_le_logb_of_le one_lt_two ‹_› (by exact_mod_cast ‹_›)

/-! ### `Real.logb_nonneg` (Mathlib) -/

-- 73
example : ∀ (lam : ℕ), 1 ≤ lam → 0 ≤ Real.logb 2 (2 * ↑lam) := by
  intros
  exact Real.logb_nonneg one_lt_two (by have := Nat.one_le_cast (α := ℝ).2 ‹_›; linarith)

-- 80
example : ∀ (K : ℕ), (1 : ℝ) ≤ ↑K → (0 : ℝ) ≤ Real.logb (2 : ℝ) ↑K := by
  intros
  exact Real.logb_nonneg one_lt_two ‹_›

-- 97
example : ∀ (s : ℕ), 1 ≤ s → 0 ≤ Real.logb 2 ↑s := by
  intros
  exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 ‹_›)

-- 98
example : ∀ {s : ℕ}, 1 ≤ s → 0 ≤ Real.logb 2 ↑s := by
  intros
  exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 ‹_›)

/-! ### `Real.mul_self_sqrt` (Mathlib) -/

-- 189
example : √2 * √2 = 2 := by
  intros
  exact Real.mul_self_sqrt zero_le_two

/-! ### `Real.one_le_rpow` (Mathlib) -/

-- 67
example : ∀ {δ : ℝ} (n : ℕ) (E : ℝ), E = 2 ^ (δ / 2 * ↑n) → 0 < δ → 1 ≤ E := by
  intros
  subst_vars; exact Real.one_le_rpow one_le_two (by positivity)

-- 179
example : ∀ (δ : ℝ) (n : ℕ) (E : ℝ), E = 2 ^ (δ / 2 * ↑n) → 0 < δ → 1 ≤ E := by
  intros
  subst_vars; exact Real.one_le_rpow one_le_two (by positivity)

-- 198
example : ∀ {δ : ℝ} (n : ℕ), (0 : ℝ) < δ → (1 : ℝ) ≤ (2 : ℝ) ^ (δ / (2 : ℝ) * ↑n) := by
  intros
  exact Real.one_le_rpow one_le_two (by first | assumption | positivity)

-- 212
example : ∀ {δ : ℝ} (n : ℕ) (E : ℝ), 0 < δ → E = 2 ^ (δ / 3 * ↑n) → 1 ≤ E := by
  intros
  subst_vars; exact Real.one_le_rpow one_le_two (by positivity)

-- 214
example : ∀ {δ : ℝ} (n : ℕ), (0 : ℝ) ≤ δ * ↑n → (1 : ℝ) ≤ (2 : ℝ) ^ (δ * ↑n) := by
  intros
  exact Real.one_le_rpow one_le_two (by first | assumption | positivity)

/-! ### `Real.rpow_le_rpow_of_exponent_le` (Mathlib) -/

-- 68
example : ∀ {δ δ' : ℝ} (n : ℕ), δ ≤ δ' → (2 : ℝ) ^ (δ * ↑n) ≤ (2 : ℝ) ^ (δ' * ↑n) := by
  intros
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)

-- 172
example : ∀ {a b : ℕ} {E : ℝ}, a ≤ b → (0 : ℝ) ≤ E → (2 : ℝ) ^ (↑a * E) ≤ (2 : ℝ) ^ (↑b * E) := by
  intros
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)

/-! ### `Real.rpow_nonneg` (Mathlib) -/

-- 180
example : ∀ (δ : ℝ) (n : ℕ), (0 : ℝ) ≤ (2 : ℝ) ^ (δ * ↑n) := by
  intros
  exact Real.rpow_nonneg zero_le_two _

/-! ### `Real.sqrt_pos` (Mathlib) -/

-- 83
example : 0 < √2 := by
  intros
  exact Real.sqrt_pos.2 two_pos

-- 316
example : ∀ (z : ℝ), 1 ≤ z → 0 < √z := by
  intros
  exact Real.sqrt_pos.2 (by first | positivity | linarith)

-- 339
example : ∀ {y : ℝ}, 0 < y → 0 < √√y := by
  intros
  exact Real.sqrt_pos.2 (by first | positivity | linarith)

/-! ### `Subtype.prop` (Mathlib) -/

-- 14
example : ∀ {I : Type} (q : I) (j : { j // id j = q }), q = ↑j := by
  intros
  rename_i j; exact j.2.symm

-- 279
example : ∀ {I : Type} (j : I) (j_1 : { j_1 // id j_1 = id j }), id j = ↑j_1 := by
  intros
  rename_i j; exact j.2.symm

/-! ### `div_le_iff₀'` (Mathlib) -/

-- 125
example : ∀ {c m : ℕ} {r : ℝ}, 1 / (↑c * Real.logb 2 (↑m + 2) ^ c) ≤ r → 1 ≤ c → 1 ≤ Real.logb 2 (↑m + 2) → 1 ≤ ↑c * Real.logb 2 (↑m + 2) ^ c * r := by
  intros
  exact (div_le_iff₀' (mul_pos (Nat.cast_pos.2 (by omega)) (pow_pos (by linarith) _))).1 ‹_›

/-! ### `div_le_one_of_le₀` (Mathlib) -/

-- 66
example : ∀ (a b : ℕ), (0 : ℕ) < b → a ≤ b → ↑a / ↑b ≤ (1 : ℝ) := by
  intros
  exact div_le_one_of_le₀ (Nat.cast_le.2 ‹_›) (Nat.cast_nonneg _)

/-! ### `div_mul_cancel₀` (Mathlib) -/

-- 326
example : ∀ (a : ℕ) (δ : ℝ), (0 : ℝ) < ↑a + (1 : ℝ) → δ / (↑a + (1 : ℝ)) * (↑a + (1 : ℝ)) ≤ δ := by
  intros
  exact (div_mul_cancel₀ _ (ne_of_gt ‹_›)).le

/-! ### `div_nonneg` (Mathlib) -/

-- 94
example : ∀ {x B : ℝ}, 0 < x → 0 ≤ B → 0 ≤ B / x := by
  intros
  exact div_nonneg ‹_› (le_of_lt ‹_›)

/-! ### `div_pos` (Mathlib) -/

-- 65
example : ∀ (a b : ℕ), (0 : ℕ) < b → (0 : ℕ) < a → (0 : ℝ) < ↑a / ↑b := by
  intros
  exact div_pos (Nat.cast_pos.2 ‹_›) (Nat.cast_pos.2 ‹_›)

-- 174
example : ∀ (k : ℕ) (δ : ℝ) (B : ℕ), (0 : ℝ) < δ → (0 : ℝ) < (1 : ℝ) + (↑k - (3 : ℝ)) * ↑B → (0 : ℝ) < δ / (2 : ℝ) / (3 : ℝ) / ((1 : ℝ) + (↑k - (3 : ℝ)) * ↑B) := by
  intros
  exact div_pos (by positivity) ‹_›

-- 192
example : ∀ (δ : ℝ) (Mc : ℕ), (0 : ℝ) < δ → (1 : ℝ) ≤ ↑Mc → (0 : ℝ) < δ / ((3 : ℝ) * ↑Mc) := by
  intros
  exact div_pos ‹_› (by linarith)

/-! ### `le_add_of_nonneg_of_le` (Mathlib) -/

-- 194
example : ∀ (n B : ℕ), (1 : ℕ) ≤ n → (1 : ℝ) ≤ ↑B + ↑n := by
  intros
  exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (Nat.one_le_cast.2 ‹_›)

/-! ### `le_trans` (Mathlib) -/

-- 5
example : ∀ (T : ℝ), 1 ≤ T → 0 ≤ T := by
  intros
  exact le_trans zero_le_one ‹_›

-- 157
example : ∀ (X : ℝ), 2 ≤ X → 1 ≤ X := by
  intros
  exact le_trans one_le_two ‹_›

-- 195
example : ∀ {K g : ℕ}, 2 ≤ K → K ≤ g → 1 ≤ g := by
  intros
  exact (Nat.le_of_succ_le ‹_›).trans ‹_›

/-! ### `lt_min` (Mathlib) -/

-- 170
example : ∀ (δ : ℝ), 0 < δ → 0 < min (δ / 2) 1 := by
  intros
  exact lt_min (by first | assumption | exact half_pos ‹_›) one_pos

-- 171
example : ∀ (δ : ℝ), 0 < δ → 0 < min δ 1 := by
  intros
  exact lt_min (by first | assumption | exact half_pos ‹_›) one_pos

/-! ### `lt_of_lt_of_le` (Mathlib) -/

-- 42
example : ∀ {n : ℕ}, (1 : ℝ) ≤ ↑n → (0 : ℝ) < ↑n := by
  intros
  exact lt_of_lt_of_le one_pos ‹_›

-- 48
example : ∀ {k : ℝ}, 1 ≤ k → 0 < k := by
  intros
  exact lt_of_lt_of_le one_pos ‹_›

-- 81
example : ∀ {ρ : ℝ}, 1 / 2 ≤ ρ → ρ < 1 → 0 < ρ := by
  intros
  rename_i h _; exact lt_of_lt_of_le one_half_pos h

-- 84
example : ∀ (ρ : ℝ), 1 / 2 ≤ ρ → 0 < ρ := by
  intros
  exact lt_of_lt_of_le one_half_pos ‹_›

-- 105
example : ∀ {k : ℝ}, 1 ≤ √k → 0 < √k := by
  intros
  exact lt_of_lt_of_le one_pos ‹_›

-- 155
example : ∀ {K : ℕ}, (2 : ℝ) ≤ ↑K → (0 : ℝ) < ↑K := by
  intros
  rename_i h; exact lt_of_lt_of_le two_pos h

-- 156
example : ∀ (X : ℝ), 2 ≤ X → 0 < X := by
  intros
  rename_i h; exact lt_of_lt_of_le two_pos h

-- 330
example : ∀ {X : ℝ}, 128 ≤ X → 0 < X := by
  intros
  rename_i h; exact lt_of_lt_of_le (by norm_num) h

/-! ### `mul_pow` (Mathlib) -/

-- 318
example : ∀ {K : ℕ}, (2 * K) ^ 3 = 8 * K ^ 3 := by
  intros
  exact mul_pow 2 _ 3

/-! ### `one_div_pos` (Mathlib) -/

-- 282
example : ∀ {T : ℕ}, let θ := (1 : ℝ) / ↑T; (2 : ℕ) ≤ T → (0 : ℝ) < θ := by
  intros
  exact one_div_pos.2 (Nat.cast_pos.2 (by omega))

/-! ### `one_le_pow₀` (Mathlib) -/

-- 25
example : ∀ (n : ℕ), (1 : ℤ) ≤ (2 : ℤ) ^ n := by
  intros
  exact one_le_pow₀ one_le_two

/-! ### `one_lt_pow₀` (Mathlib) -/

-- 183
example : ∀ {c : ℕ} (lam : ℕ), (1 : ℕ) ≤ lam → (1 : ℤ) < (2 : ℤ) ^ ((2 : ℕ) * lam) ^ c := by
  intros
  exact one_lt_pow₀ one_lt_two (by positivity)

-- 263
example : ∀ (p μ : ℕ), 0 < μ → ∀ [x3 : Fact (Nat.Prime p)], 1 < p ^ μ := by
  intros
  exact one_lt_pow₀ (Nat.Prime.one_lt Fact.out) (by omega)

/-! ### `pow_add` (Mathlib) -/

-- 56
example : ∀ (x₀ l : ℕ), 8 * 2 ^ (3 * l + x₀) = 2 ^ (3 * (l + 1) + x₀) := by
  intros
  exact (pow_add 2 3 _).symm.trans (by ring)

-- 133
example : ∀ (g a : ℕ), a = g ^ 2 → g ^ 4 = a * a := by
  intros
  subst_vars; exact pow_add _ 2 2

-- 235
example : ∀ (e : ℕ), 2 ^ (2 + e) = 4 * 2 ^ e := by
  intros
  exact pow_add 2 2 _

/-! ### `pow_le_pow_right₀` (Mathlib) -/

-- 60
example : ∀ (A1 A2 P B : ℕ), (1 : ℝ) ≤ HAdd.hAdd (α := ℝ) ↑P ↑B → HAdd.hAdd (α := ℝ) ↑P ↑B ^ A1 ≤ HAdd.hAdd (α := ℝ) ↑P ↑B ^ max A1 A2 := by
  intros
  exact pow_le_pow_right₀ ‹_› (le_max_left _ _)

/-! ### `rfl` (Mathlib) -/

-- 106
example : ∀ {p : ℝ} (n : ℕ), let E := ⌊p ^ 2 * ↑n⌋₊; E = ⌊p ^ 2 * ↑n⌋₊ := by
  intros
  rfl

-- 107
example : ∀ {p : ℝ} (n : ℕ), let E := ⌊p ^ 2 * ↑n⌋₊; ⌊p ^ 2 * ↑n⌋₊ = E := by
  intros
  rfl

end Paclib
