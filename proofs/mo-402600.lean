import OMAStatements.S_mo_402600
import Mathlib

-- Credit: @Oceanswave

/-!
Law of quadratic reciprocity for the Jacobi symbol: for odd natural numbers `a`
and `b`, `jacobiSym (a : ℤ) b = (-1) ^ (a / 2 * (b / 2)) * jacobiSym (b : ℤ) a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro _ _ ha hb
  exact jacobiSym.quadratic_reciprocity ha hb
