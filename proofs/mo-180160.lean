import OMAStatements.S_mo_180160

/-!
# Proof of MathOverflow 180160

For a Galton–Watson process with `Bin(n, p)` offspring starting from a single individual, the
probability generating function of the `i`-th generation satisfies
`∫⁻ k, ofReal (t ^ k) ∂(μ i) = ofReal ((offspring n p)^[i] t)` for all `t ≥ 0`, proved by
induction on `i` using the binomial generating function and `Measure.lintegral_bind`. For any
`s > 1`, Markov's inequality on `k ↦ s ^ k` yields the exponential upper tail bound.
-/

-- Credit: @Oceanswave

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  intro n p μ hμ0 hμ_step i m s hs
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hoff_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ OMA.S_mo_180160.offspring n p t := by
    intro t ht
    unfold OMA.S_mo_180160.offspring
    exact pow_nonneg (by nlinarith) n
  have hpgf_bin : ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
      ∫⁻ k, ENNReal.ofReal (t ^ k) ∂(binomial N p) =
        ENNReal.ofReal ((1 - (p : ℝ) + (p : ℝ) * t) ^ N) := by
    intro N t ht
    rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
    have hterm : ∀ k ∈ Finset.Iic N,
        ∫⁻ x, ENNReal.ofReal (t ^ x) ∂
          (ENNReal.ofReal ((N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k)) •
            Measure.dirac k) =
        ENNReal.ofReal (((p : ℝ) * t) ^ k * (1 - (p : ℝ)) ^ (N - k) * (N.choose k : ℝ)) := by
      intro k _
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      have hnn : 0 ≤ (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
      rw [← ENNReal.ofReal_mul hnn]
      congr 1
      rw [mul_pow]
      ring
    rw [Finset.sum_congr rfl hterm]
    have hIic : Finset.Iic N = Finset.range (N + 1) := by
      ext k
      simp
    rw [hIic, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hp0 ht) _) (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)]
    congr 1
    rw [show (1 - (p : ℝ) + (p : ℝ) * t) = (p : ℝ) * t + (1 - (p : ℝ)) by ring, add_pow]
  have hind : ∀ (j : ℕ) (t : ℝ), 0 ≤ t →
      ∫⁻ k, ENNReal.ofReal (t ^ k) ∂(μ j) =
        ENNReal.ofReal ((OMA.S_mo_180160.offspring n p)^[j] t) := by
    intro j
    induction j with
    | zero =>
      intro t _
      rw [hμ0, lintegral_dirac]
      simp
    | succ j ih =>
      intro t ht
      rw [hμ_step j, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable]
      simp_rw [hpgf_bin _ t ht, pow_mul]
      rw [Function.iterate_succ_apply]
      exact ih (OMA.S_mo_180160.offspring n p t) (hoff_nonneg t ht)
  have hsm_ne0 : ENNReal.ofReal (s ^ m) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (by linarith) m)).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hsm_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  calc ENNReal.ofReal (s ^ m) * μ i {k | m ≤ k}
      = ∫⁻ _ in {k | m ≤ k}, ENNReal.ofReal (s ^ m) ∂(μ i) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ k in {k | m ≤ k}, ENNReal.ofReal (s ^ k) ∂(μ i) :=
        setLIntegral_mono' MeasurableSet.of_discrete fun k hk =>
          ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by linarith) hk)
    _ ≤ ∫⁻ k, ENNReal.ofReal (s ^ k) ∂(μ i) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((OMA.S_mo_180160.offspring n p)^[i] s) := hind i s (by linarith)
