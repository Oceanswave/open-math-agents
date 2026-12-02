import OMAStatements.S_mo_393270
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_393270.main := by
  intro s c
  have hlhs : (∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-s * Real.log x / 2) * Real.sinh (0 * (Real.arctan x + c)) *
      Real.cos (0 * Real.log x / 2) * Real.cos (s * (Real.arctan x + c)) /
      Real.sinh (Real.pi * x)) = 0 := by
    simp only [zero_mul, Real.sinh_zero, mul_zero, zero_div, MeasureTheory.integral_zero]
  have hrhs : (∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-s * Real.log x / 2) * Real.cosh (0 * (Real.arctan x + c)) *
      Real.sin (0 * Real.log x / 2) * Real.sin (s * (Real.arctan x + c)) /
      Real.sinh (Real.pi * x)) = 0 := by
    simp only [zero_mul, zero_div, Real.sin_zero, mul_zero, MeasureTheory.integral_zero]
  exact hlhs.trans hrhs.symm
