import OMAStatements.S_mo_251895
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : ℝ) = 1 := congrFun h 0
    exact zero_ne_one h0
  · intro x
    exact ⟨deriv_const x (0 : ℝ), deriv_const x (1 : ℝ)⟩
  · intro _
    simp only [deriv_const, zero_mul, MeasureTheory.integral_zero, and_self]
