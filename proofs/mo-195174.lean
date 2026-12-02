import OMAStatements.S_mo_195174
import Mathlib

-- Credit: @Oceanswave

/-!
Dirichlet's Diophantine approximation theorem for irrational numbers: for every irrational real
number `ξ`, there are infinitely many rationals `q` with `|ξ - q| < 1 / (q.den : ℝ) ^ 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195174.main :=
  fun _ hξ => Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ
