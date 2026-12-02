import OMAStatements.S_mo_351608
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_351608

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h00 : ((X * Y) 0 0).im = ((Y * X) 0 0).im := congrArg (fun M => (M 0 0).im) h
    have hl : ((X * Y) 0 0).im = 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, X, Y]
    have hr : ((Y * X) 0 0).im = -1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, X, Y]
    linarith
  · intro h
    have h01 : ((X * Z) 0 1).re = ((Z * X) 0 1).re := congrArg (fun M => (M 0 1).re) h
    have hl : ((X * Z) 0 1).re = -1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, X, Z]
    have hr : ((Z * X) 0 1).re = 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, X, Z]
    linarith
  · intro h
    have h01 : ((Y * Z) 0 1).im = ((Z * Y) 0 1).im := congrArg (fun M => (M 0 1).im) h
    have hl : ((Y * Z) 0 1).im = 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, Y, Z]
    have hr : ((Z * Y) 0 1).im = -1 := by simp [Matrix.mul_apply, Fin.sum_univ_two, Y, Z]
    linarith
