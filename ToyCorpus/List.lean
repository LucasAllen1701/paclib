/-!
# Toy corpus: lists

Repetitive structural inductions over lists. Core Lean only.
-/

namespace Toy.List

variable {α β : Type}

theorem append_nil' (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, ih]
theorem nil_append' (xs : List α) : [] ++ xs = xs := rfl
theorem append_assoc' (xs ys zs : List α) : xs ++ ys ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, List.cons_append, List.cons_append, ih]
theorem length_append' (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega
theorem length_map' (f : α → β) (xs : List α) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
theorem map_append' (f : α → β) (xs ys : List α) : (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
theorem map_id' (xs : List α) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp
theorem map_map' (f : α → β) (g : β → α) (xs : List α) :
    (xs.map f).map g = xs.map (g ∘ f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp
theorem length_reverse' (xs : List α) : xs.reverse.length = xs.length := by simp
theorem reverse_append' (xs ys : List α) : (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  simp
theorem reverse_reverse' (xs : List α) : xs.reverse.reverse = xs := by simp
theorem length_replicate' (n : Nat) (a : α) : (List.replicate n a).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp
theorem mem_append_left' {a : α} {xs : List α} (ys : List α) (h : a ∈ xs) : a ∈ xs ++ ys :=
  List.mem_append.mpr (Or.inl h)
theorem mem_append_right' {a : α} (xs : List α) {ys : List α} (h : a ∈ ys) : a ∈ xs ++ ys :=
  List.mem_append.mpr (Or.inr h)
theorem mem_map_of_mem' (f : α → β) {a : α} {xs : List α} (h : a ∈ xs) : f a ∈ xs.map f :=
  List.mem_map.mpr ⟨a, h, rfl⟩
theorem length_cons' (x : α) (xs : List α) : (x :: xs).length = xs.length + 1 := rfl
theorem length_pos_of_mem' {a : α} {xs : List α} (h : a ∈ xs) : 0 < xs.length := by
  cases xs with
  | nil => cases h
  | cons y ys => simp
theorem append_ne_nil_left (xs ys : List α) (h : xs ≠ []) : xs ++ ys ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => simp
theorem length_append_comm (xs ys : List α) : (xs ++ ys).length = (ys ++ xs).length := by
  simp; omega
theorem length_append_three (xs ys zs : List α) :
    (xs ++ ys ++ zs).length = xs.length + ys.length + zs.length := by simp; omega
theorem filter_length_le (p : α → Bool) (xs : List α) : (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p x
    · simp [h]; omega
    · simp [h]; omega
theorem sum_append' (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega
theorem sum_replicate' (n k : Nat) : (List.replicate n k).sum = n * k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem length_of_append_nil (xs : List α) (h : (xs ++ []).length = 3) : xs.length = 3 := by
  simp at h
  exact h
theorem pos_of_length_append (xs ys : List α) (h : 0 < (xs ++ ys).length) :
    0 < xs.length + ys.length := by
  simp only [List.length_append] at h
  exact h

end Toy.List
