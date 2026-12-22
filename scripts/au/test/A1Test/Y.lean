import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.Field.GeomSum

open ArithmeticFunction
open ArithmeticFunction.sigma

namespace A1TestY

theorem sigma_two_pow_5 (k : ℕ) : (σ 1) (2 ^ (k + 5)) = 2 ^ (k + 5 + 1) - 1 := by
  grind [ArithmeticFunction.sigma_one_apply_prime_pow, Nat.prime_two, Nat.geomSum_eq]

theorem filler_Y (n : ℕ) : n + 0 = n := by simp

end A1TestY
