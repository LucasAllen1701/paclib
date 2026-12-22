import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.Field.GeomSum

open ArithmeticFunction
open ArithmeticFunction.sigma

namespace A1TestX

theorem sigma_two_pow_3 (k : ℕ) : (σ 1) (2 ^ (k + 3)) = 2 ^ (k + 3 + 1) - 1 := by
  grind [ArithmeticFunction.sigma_one_apply_prime_pow, Nat.prime_two, Nat.geomSum_eq]

theorem filler_X (n : ℕ) : n + 0 = n := by simp

end A1TestX
