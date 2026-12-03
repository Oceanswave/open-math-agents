import OMAStatements.S_arxiv_2605_06845
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2605.06845`: Inverting the bound `x ≤ M y log y`

From `exp (1 / M) ≤ x` and `M > 0`, taking logarithms yields `1 / M ≤ log x`, so
`1 ≤ M * log x`. Thus `M * log x > 0`, and it suffices to prove `x ≤ y * (M * log x)`.
If `x ≤ y`, then `x ≤ x * (M * log x) ≤ y * (M * log x)` since `1 ≤ M * log x`.
If `y < x`, then `log y < log x`, so `x ≤ M * y * log y ≤ M * y * log x = y * (M * log x)`.
-/

namespace OMA.S_arxiv_2605_06845.ProofAux

private lemma main_proof :
    ∀ x y M : ℝ, 0 < x → 0 < y → 0 < M → x ≤ M * y * Real.log y →
      Real.exp (1 / M) ≤ x → x / (M * Real.log x) ≤ y := by
  intro x y M hx hy hM hbound hexp
  have hlog : 1 / M ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos (1 / M)) hexp
    rwa [Real.log_exp] at h1
  have hMlog : 1 ≤ M * Real.log x := by
    have h1 := mul_le_mul_of_nonneg_left hlog hM.le
    rwa [mul_one_div_cancel hM.ne'] at h1
  have hMlog_pos : 0 < M * Real.log x := lt_of_lt_of_le zero_lt_one hMlog
  rw [div_le_iff₀ hMlog_pos]
  rcases le_or_gt x y with hxy | hyx
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * (M * Real.log x) := mul_le_mul_of_nonneg_left hMlog hx.le
      _ ≤ y * (M * Real.log x) := mul_le_mul_of_nonneg_right hxy hMlog_pos.le
  · have hlog_lt : Real.log y < Real.log x := Real.log_lt_log hy hyx
    have hMy_pos : 0 < M * y := mul_pos hM hy
    have hmul : M * y * Real.log y ≤ M * y * Real.log x :=
      mul_le_mul_of_nonneg_left hlog_lt.le hMy_pos.le
    calc x ≤ M * y * Real.log y := hbound
      _ ≤ M * y * Real.log x := hmul
      _ = y * (M * Real.log x) := by ring

end OMA.S_arxiv_2605_06845.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main :=
  OMA.S_arxiv_2605_06845.ProofAux.main_proof
