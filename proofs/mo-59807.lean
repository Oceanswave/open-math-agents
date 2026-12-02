import OMAStatements.S_mo_59807
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    refine ⟨x 0 - x 1, ?_⟩
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change x 0 - x 1 = (x 0 - x 1) * 1; ring
    · change x 1 - x 0 = (x 0 - x 1) * -1; ring
    · change x 2 - x 2 = (x 0 - x 1) * 0; ring
  · intro t
    refine ⟨![t, 0, -t], ?_, ?_⟩
    · change t + 0 + -t = 0; ring
    · funext i
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · change t - 0 = t * 1; ring
      · change 0 - t = t * -1; ring
      · change -t - -t = t * 0; ring
  · intro h
    have h0 : (1 : K) = 0 := congrFun h 0
    exact one_ne_zero h0
