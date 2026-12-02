import OMAStatements.S_mo_224874
import Mathlib

-- Credit: @Oceanswave

/-!
The Euclidean algorithm recursion step: `Nat.gcd m n = Nat.gcd (n % m) m` for all natural numbers
`m` and `n`, directly from `Nat.gcd_rec`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224874.main :=
  Nat.gcd_rec
