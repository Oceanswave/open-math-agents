import OMAStatements.S_mo_450922
import Mathlib

-- Credit: @Oceanswave

/-!
Closed-form formula for the Catalan numbers: `catalan n = n.centralBinom / (n + 1)` for all `n`,
directly from `catalan_eq_centralBinom_div`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450922.main :=
  catalan_eq_centralBinom_div
