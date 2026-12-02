import OMAStatements.S_mo_466462
import Mathlib

-- Credit: @Oceanswave

/-!
Chebyshev's classical upper bound on the primorial: the product of all primes up to `n` is at most
`4 ^ n`, proved directly via `primorial_le_four_pow`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466462.main :=
  primorial_le_four_pow
