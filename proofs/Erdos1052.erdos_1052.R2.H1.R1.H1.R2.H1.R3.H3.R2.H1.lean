import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H3.R2.H1
-- Credit: @Oceanswave

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H3.R2.H1`

For an odd prime `p` with either `Even e` or `p % 4 = 1`, we have `p ^ e ≡ 1 [MOD 4]`, hence
`(1 + p ^ e) % 4 = 2`. Therefore `2 ^ 1 ∣ 1 + p ^ e` and `¬ 2 ^ 2 ∣ 1 + p ^ e`, giving
`(1 + p ^ e).factorization 2 = 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H1 := by
  intro p e hp hp2 hcase
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpow : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, rfl⟩ | hp4
    · have hp2_mod : p ^ 2 % 4 = 1 := by
        rw [sq, Nat.mul_mod]
        have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h4 with h | h <;> simp [h]
      have hmod : p ^ (k + k) ≡ 1 [MOD 4] := by
        rw [← two_mul, pow_mul]
        simpa only [one_pow] using (show p ^ 2 ≡ 1 [MOD 4] from hp2_mod).pow k
      exact hmod
    · have hmod : p ^ e ≡ 1 [MOD 4] := by
        simpa only [one_pow] using (show p ≡ 1 [MOD 4] from hp4).pow e
      exact hmod
  have hne : 1 + p ^ e ≠ 0 := by omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization hne, pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro h2
    have hdvd : 2 ^ 2 ∣ 1 + p ^ e := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h2
    have h4 : (1 + p ^ e) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    omega
  omega
