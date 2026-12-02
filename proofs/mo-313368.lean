import OMAStatements.S_mo_313368
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [MonoidAlgebra.single_ne_zero]
    norm_num
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single, mul_one]
    congr 1
    norm_num
  · have hnorm : ‖(-(1 : ℂ)) / (2 : ℂ)‖ < 1 := by
      rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]
      norm_num
    have hsum := hasSum_geometric_of_norm_lt_one hnorm
    have hfun : (fun n : ℕ => ((-(1 : ℂ)) / (2 : ℂ)) ^ n) =
        (fun n : ℕ => (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) := by
      funext n
      rw [← mul_pow]
      congr 1
      ring
    have hval : (1 - (-(1 : ℂ)) / (2 : ℂ))⁻¹ = (2 / 3 : ℂ) := by norm_num
    rwa [hfun, hval] at hsum
