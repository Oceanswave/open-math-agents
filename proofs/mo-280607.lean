import OMAStatements.S_mo_280607
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (Polynomial.eval (-1 : ℚ)) h
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat] at h1
  have hl : (1 - (-1 : ℚ) ^ 2) = 0 := by norm_num
  have hr : (1 - 2 * (-1 : ℚ) ^ 2 + (-1 : ℚ) ^ 3) = -2 := by norm_num
  rw [hl, hr] at h1
  rcases n with _ | k
  · norm_num at h1
  · rw [zero_pow (Nat.succ_ne_zero k)] at h1
    norm_num at h1
