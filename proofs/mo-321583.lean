import OMAStatements.S_mo_321583
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-321583`: reduces both regimes (`q > 1` via `r = q⁻¹` and `0 < q < 1` via
`r = q`) to the Lambert-series divisor identity `tsum_pow_div_one_sub_eq_tsum_sigma` and
`summable_norm_pow_mul_geometric_div_one_sub`, while divergence for `0 < q < 1` follows because
every term is at least `1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  refine ⟨fun hq => ?_, fun hq0 hq1 => ?_⟩
  · have hq0 : 0 < q := by linarith
    have hr : ‖q⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0)]
      exact inv_lt_one_of_one_lt₀ hq
    have hterm : ∀ n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) =
        -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := fun n => by
      have hqn : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq (PNat.ne_zero n)
      have hqne : q ^ (n : ℕ) ≠ 0 := by positivity
      have h1 : 1 - q ^ (n : ℕ) ≠ 0 := by linarith
      have h2 : 1 - q⁻¹ ^ (n : ℕ) ≠ 0 := by
        rw [inv_pow]
        have hlt : (q ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqn
        linarith
      rw [eq_neg_iff_add_eq_zero, div_add_div _ _ h1 h2, div_eq_zero_iff]
      left
      rw [inv_pow]
      calc (n : ℝ) ^ a * (1 - (q ^ (n : ℕ))⁻¹) +
            (1 - q ^ (n : ℕ)) * ((n : ℝ) ^ a * (q ^ (n : ℕ))⁻¹)
          = (n : ℝ) ^ a * (1 - q ^ (n : ℕ) * (q ^ (n : ℕ))⁻¹) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hqne, sub_self, mul_zero]
    have hsum : Summable (fun n : ℕ+ => (n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) :=
      (summable_norm_pow_mul_geometric_div_one_sub a hr).comp_injective PNat.coe_injective
    refine ⟨?_, ?_⟩
    · simp_rw [hterm]
      exact hsum.neg
    · simp_rw [hterm]
      rw [tsum_neg, tsum_pow_div_one_sub_eq_tsum_sigma hr a]
  · have hr : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq0]
      exact hq1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hs
      have hinj : Function.Injective (fun n : ℕ => (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)) :=
        fun _ _ h => Nat.succ.inj (Subtype.ext_iff.mp h)
      have hlim := (hs.comp_injective hinj).tendsto_atTop_zero
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      have hlt : |((N : ℝ) + 1) ^ a / (1 - q ^ (N + 1))| < 1 := by
        have h := hN N le_rfl
        change dist ((((N + 1 : ℕ) : ℝ) ^ a) / (1 - q ^ (N + 1))) 0 < 1 at h
        simpa only [Real.dist_eq, sub_zero, Nat.cast_add, Nat.cast_one] using h
      have hqn_pos : 0 < q ^ (N + 1) := pow_pos hq0 (N + 1)
      have hqn_lt : q ^ (N + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero N)
      have hden : 0 < 1 - q ^ (N + 1) := by linarith
      have hnum : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ a :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have hge : 1 ≤ ((N : ℝ) + 1) ^ a / (1 - q ^ (N + 1)) :=
        (one_le_div hden).mpr (by linarith)
      have habs := le_abs_self (((N : ℝ) + 1) ^ a / (1 - q ^ (N + 1)))
      linarith
    · intro N
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hqn_lt : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      have hden : 1 - q ^ n ≠ 0 := by linarith
      rw [div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
      ring
    · exact (summable_norm_pow_mul_geometric_div_one_sub a hr).comp_injective PNat.coe_injective
    · exact tsum_pow_div_one_sub_eq_tsum_sigma hr a
