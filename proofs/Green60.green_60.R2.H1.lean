import OMAReductions.R_Green60_green_60_R2
import Mathlib

-- Proof of step Green60.green_60.R2.H1
-- Credit: @Oceanswave

/-!
# Proof of `Green60.green_60.R2.H1`

Takes `c = 1 / (k : ℝ) > 0` and raises the integer inequality `A.card ^ (k + 1) ≤ (A + A).card ^ k`
to the `(1 / (k : ℝ))`-th real power, yielding `((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c)`.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, hbound⟩
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr hkR
  refine ⟨1 / (k : ℝ), hc, fun A hsq hcard => ?_⟩
  have hreal : (A.card : ℝ) ^ (k + 1) ≤ ((A + A).card : ℝ) ^ k := by
    exact_mod_cast hbound A hsq hcard
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hAA_nn : (0 : ℝ) ≤ ((A + A).card : ℝ) := Nat.cast_nonneg _
  have hexp : ((k + 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 1 + 1 / (k : ℝ) := by
    push_cast
    rw [add_mul, mul_one_div_cancel hkR.ne', one_mul]
  calc
    (A.card : ℝ) ^ (1 + 1 / (k : ℝ))
      = (A.card : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / (k : ℝ))) := by rw [hexp]
    _ = ((A.card : ℝ) ^ ((k + 1 : ℕ) : ℝ)) ^ (1 / (k : ℝ)) := Real.rpow_mul hA_nn _ _
    _ = ((A.card : ℝ) ^ (k + 1)) ^ (1 / (k : ℝ)) := by rw [Real.rpow_natCast]
    _ ≤ (((A + A).card : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (pow_nonneg hA_nn _) hreal hc.le
    _ = (((A + A).card : ℝ) ^ (k : ℝ)) ^ (1 / (k : ℝ)) := by rw [← Real.rpow_natCast]
    _ = ((A + A).card : ℝ) ^ ((k : ℝ) * (1 / (k : ℝ))) := (Real.rpow_mul hAA_nn _ _).symm
    _ = ((A + A).card : ℝ) ^ (1 : ℝ) := by rw [mul_one_div_cancel hkR.ne']
    _ = ((A + A).card : ℝ) := Real.rpow_one _
