import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R2
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H2.R2.H2
-- Credit: @Oceanswave

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H2.R2.H2`

From `2 ^ a + 1 ≤ B` we immediately obtain `2 ^ a ≤ B`, and `Nat.le_log_of_pow_le` yields
`a ≤ Nat.log 2 B`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R2.H2 :=
  fun _ _ h => Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
