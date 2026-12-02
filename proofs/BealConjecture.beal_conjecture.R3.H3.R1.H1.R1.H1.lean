import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H1`

Reduces the cubed-sum-and-quotient hypothesis directly to Fermat's Last Theorem for exponent 3
(`fermatLastTheoremThree`).
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht hdiv
  have hab_le : a * b ≤ a ^ 2 + b ^ 2 := by
    by_cases h : a ≤ b <;> nlinarith
  have hdvd : a + b ∣ a ^ 3 + b ^ 3 := by
    refine ⟨a ^ 2 + b ^ 2 - a * b, ?_⟩
    zify [hab_le]
    ring
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    omega
  have heq : a ^ 3 + b ^ 3 = (s * t) ^ 3 := by
    calc a ^ 3 + b ^ 3
        = (a + b) * ((a ^ 3 + b ^ 3) / (a + b)) := (Nat.mul_div_cancel' hdvd).symm
      _ = s ^ 3 * t ^ 3 := by rw [hdiv, hs]
      _ = (s * t) ^ 3 := by ring
  exact fermatLastTheoremThree a b (s * t) ha.ne' hb.ne' (mul_ne_zero hs0 (by omega)) heq
