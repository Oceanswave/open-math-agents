import OMAStatements.S_mo_247468
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  refine ⟨?_, ?_⟩
  · have hsub : 1 - μ - 1 = -μ := by ring
    rw [div_mul_cancel₀ _ hs.ne', hsub, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    have h1 : 1 - μ ≤ w * s := by linarith [(abs_le.mp hw).1]
    have h2 : (1 - μ) / s ≤ w := (div_le_iff₀ hs).mpr h1
    rw [abs_of_nonneg (div_nonneg (by linarith) hs.le)]
    exact h2.trans (le_abs_self w)
