import OMAReductions.R_Erdos734_erdos_734_R2
import Mathlib

-- Proof of step Erdos734.erdos_734.R2.H1
-- Credit: @Oceanswave

/-!
# Proof of `Erdos734.erdos_734.R2.H1`

Takes `C' = Real.sqrt (C : ℝ) + 1 > 0` and takes square roots of the integer inequality
`({e ∈ H | e.card = t}.card) ^ 2 ≤ C * n` to obtain `({e ∈ H | e.card = t}.card : ℝ) ≤ C' * √n`.
-/

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hEv⟩
  refine ⟨Real.sqrt (C : ℝ) + 1, add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one, ?_⟩
  filter_upwards [hEv] with n hn
  rcases hn with ⟨H, hPBD, hlt, hcount⟩
  refine ⟨H, hPBD, hlt, fun t => ?_⟩
  have ht : (({e ∈ H | e.card = t}.card : ℝ)) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast hcount t
  calc
    ({e ∈ H | e.card = t}.card : ℝ)
      = Real.sqrt ((({e ∈ H | e.card = t}.card : ℝ)) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt ((C : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt ht
    _ = Real.sqrt (C : ℝ) * Real.sqrt (n : ℝ) := Real.sqrt_mul (Nat.cast_nonneg C) (n : ℝ)
    _ ≤ (Real.sqrt (C : ℝ) + 1) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
