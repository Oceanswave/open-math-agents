import OMAStatements.S_mo_148947
import Mathlib

-- Credit: @Oceanswave

/-!
# Continuity of minimizer of `w * g + h` under uniform quadratic growth

Adding the optimality inequalities at `w` (evaluated at `x w₀`) and at `w₀`
(evaluated at `x w`) cancels `h` and gives
`2 * c * dist (x w) (x w₀) ^ 2 ≤ (w - w₀) * (g (x w₀) - g (x w)) ≤ 2 * B * |w - w₀|`.
Taking `δ = c * ε ^ 2 / (B + 1)` proves continuity of `x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  have hB1 : 0 < B + 1 := by linarith
  refine ⟨c * ε ^ 2 / (B + 1), div_pos (mul_pos hc (pow_pos hε 2)) hB1, fun w hw => ?_⟩
  have h1 := hmin w (x w₀)
  have h2 := hmin w₀ (x w)
  rw [dist_comm (x w₀) (x w)] at h2
  have hsum : 2 * c * dist (x w) (x w₀) ^ 2 ≤ (w - w₀) * (g (x w₀) - g (x w)) := by
    have hident :
        (w - w₀) * (g (x w₀) - g (x w)) - 2 * c * dist (x w) (x w₀) ^ 2 =
        ((w * g (x w₀) + h (x w₀)) - (w * g (x w) + h (x w) + c * dist (x w) (x w₀) ^ 2)) +
        ((w₀ * g (x w) + h (x w)) - (w₀ * g (x w₀) + h (x w₀) + c * dist (x w) (x w₀) ^ 2)) := by
      ring
    linarith
  obtain ⟨hg0l, hg0u⟩ := abs_le.mp (hg (x w₀))
  obtain ⟨hgwl, hgwu⟩ := abs_le.mp (hg (x w))
  have hgdiff : |g (x w₀) - g (x w)| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : (w - w₀) * (g (x w₀) - g (x w)) ≤ |w - w₀| * (2 * B) := by
    calc (w - w₀) * (g (x w₀) - g (x w))
        ≤ |(w - w₀) * (g (x w₀) - g (x w))| := le_abs_self _
      _ = |w - w₀| * |g (x w₀) - g (x w)| := abs_mul _ _
      _ ≤ |w - w₀| * (2 * B) := mul_le_mul_of_nonneg_left hgdiff (abs_nonneg _)
  rw [Real.dist_eq] at hw
  have hmul : |w - w₀| * (B + 1) < c * ε ^ 2 := (lt_div_iff₀ hB1).mp hw
  have hbound : |w - w₀| * (2 * B) < 2 * c * ε ^ 2 := by
    have hring :
        2 * c * ε ^ 2 - |w - w₀| * (2 * B) =
        2 * (c * ε ^ 2 - |w - w₀| * (B + 1)) + 2 * |w - w₀| := by
      ring
    linarith [abs_nonneg (w - w₀)]
  have h2c : 0 < 2 * c := by linarith
  have hstrict : (2 * c) * dist (x w) (x w₀) ^ 2 < (2 * c) * ε ^ 2 := by linarith
  have hsq : dist (x w) (x w₀) ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hstrict h2c.le
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
