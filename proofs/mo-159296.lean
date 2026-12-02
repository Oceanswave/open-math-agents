import OMAStatements.S_mo_159296
import Mathlib

-- Credit: @Oceanswave

/-!
Every natural number `n` decomposes as `b ^ 2 * a` with `a` square-free (`Nat.sq_mul_squarefree`),
handling `n = 0` via `a = 1, b = 0` and positive `n` by factoring out the largest square divisor.
-/

theorem OMA.solution : type_of% @OMA.S_mo_159296.main :=
  Nat.sq_mul_squarefree
