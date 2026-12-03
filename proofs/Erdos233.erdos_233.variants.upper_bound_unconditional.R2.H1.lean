import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2
import Mathlib

/-!
# Proof of `OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1`

From `2 ^ Nat.log 2 N ≤ N` for `N ≥ 2` we obtain `Nat.log 2 N * Real.log 2 ≤ Real.log N`, and
since `1 / 2 ≤ Real.log 2`, we have `(Nat.log 2 N : ℝ) ≤ 2 * Real.log N`, hence
`(Nat.log 2 N : ℝ) ^ 4 ≤ 16 * (Real.log N) ^ 4`. Thus the integer upper bound with constant `C`
implies the real `IsBigO` bound with constant `16 * C`.
-/

-- Credit: @Oceanswave

theorem OMA.solution :
    OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hC⟩
  refine Asymptotics.IsBigO.of_bound (16 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hnatlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hpow4 : (Nat.log 2 N : ℝ) ^ 4 ≤ 16 * Real.log (N : ℝ) ^ 4 := by
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)) hnatlog 4
    linarith [show (2 * Real.log (N : ℝ)) ^ 4 = 16 * Real.log (N : ℝ) ^ 4 by ring]
  have hsum : (∑ n ∈ Finset.range N, ((primeGap n : ℝ) ^ 2)) ≤
      (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by
    have h0 : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        ((C * N * (Nat.log 2 N) ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr (hC N hN₀)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h0
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hlog_nonneg 4))]
  have hCN : 0 ≤ (C : ℝ) * (N : ℝ) := mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg N)
  calc
    (∑ n ∈ Finset.range N, ((primeGap n : ℝ) ^ 2))
      ≤ (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := hsum
    _ ≤ (C : ℝ) * (N : ℝ) * (16 * Real.log (N : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hpow4 hCN
    _ = 16 * (C : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ 4) := by ring
