import OMAStatements.S_mo_319154
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  set d : ℝ := B + C * A + 1
  have hd : 0 < d := by linarith
  set e : ℝ := B / d
  have he : 0 < e := div_pos hB hd
  have hed : e * d = B := div_mul_cancel₀ B hd.ne'
  have he1 : e < 1 := (div_lt_one hd).mpr (by linarith)
  have hsq_lt : e ^ 2 < e := by
    rw [sq]
    calc e * e < 1 * e := mul_lt_mul_of_pos_right he1 he
      _ = e := one_mul e
  have hCA_sq : C * A * e ^ 2 < B := by
    have h1 : C * A * e ^ 2 ≤ C * A * e := mul_le_mul_of_nonneg_left hsq_lt.le hCA
    have h2 : C * A * e < B := by
      have hexp : e * B + C * A * e + e = B := by
        calc e * B + C * A * e + e = e * (B + C * A + 1) := by ring
          _ = B := hed
      have heB : 0 < e * B := mul_pos he hB
      linarith
    exact lt_of_le_of_lt h1 h2
  refine ⟨e, he, ?_⟩
  have h4 : C * A * e ^ 4 = C * A * e ^ 2 * e ^ 2 := by ring
  rw [h4]
  exact mul_lt_mul_of_pos_right hCA_sq (pow_pos he 2)
