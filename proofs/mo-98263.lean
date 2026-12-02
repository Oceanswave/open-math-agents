import OMAStatements.S_mo_98263

/-!
# Proof of MathOverflow 98263

For frequencies inside the sampled band `|y| ≤ R`, choose `s ∈ samples` with `|y - s| ≤ δ` and
apply the mean value theorem to `𝓕 f`, using `Real.hasDerivAt_fourier` to bound
`‖deriv (𝓕 f) w‖ ≤ 2 * π * ∫ x, ‖x • f x‖`. For frequencies outside the band (`|y| > R`),
`Real.fourier_deriv` gives `𝓕 (deriv f) y = (2 * π * I * y) • 𝓕 f y`, yielding
`‖𝓕 f y‖ ≤ (∫ x, ‖deriv f x‖) / (2 * π * |y|) ≤ (∫ x, ‖deriv f x‖) / (2 * π * R)`.
-/

-- Credit: @Oceanswave

open MeasureTheory
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hdiff hderiv hmom R δ M samples hR hnet hsamples y
  by_cases hy : |y| ≤ R
  · refine le_trans ?_ (le_max_left _ _)
    obtain ⟨s, hs, hys⟩ := hnet y hy
    have hMs : ‖𝓕 f s‖ ≤ M := hsamples s hs
    have hdiffF : ∀ w ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (𝓕 f) w :=
      fun w _ => (Real.hasDerivAt_fourier hf hmom w).differentiableAt
    have hboundF : ∀ w ∈ (Set.univ : Set ℝ),
        ‖deriv (𝓕 f) w‖ ≤ 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ := by
      intro w _
      rw [(Real.hasDerivAt_fourier hf hmom w).deriv, Real.fourier_real_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [Circle.norm_smul]
      have hpt : ∀ x : ℝ, ‖((-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • f x)‖ =
          (2 * Real.pi) * ‖x • f x‖ := by
        intro x
        have hsmul : ((-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • f x) =
            (-2 * (Real.pi : ℂ) * Complex.I) • (x • f x) := by
          simp only [smul_eq_mul, Complex.real_smul]
          ring
        rw [hsmul, norm_smul]
        simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      simp_rw [hpt]
      exact integral_const_mul (2 * Real.pi) _
    have hmvt : ‖𝓕 f y - 𝓕 f s‖ ≤ (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * ‖y - s‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le hdiffF hboundF convex_univ
        (Set.mem_univ s) (Set.mem_univ y)
    have hC_nonneg : 0 ≤ 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    calc ‖𝓕 f y‖ = ‖𝓕 f s + (𝓕 f y - 𝓕 f s)‖ := by rw [add_sub_cancel]
      _ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := norm_add_le _ _
      _ ≤ M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * ‖y - s‖ := add_le_add hMs hmvt
      _ = M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * |y - s| := by rw [Real.norm_eq_abs]
      _ ≤ M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hys hC_nonneg)
  · refine le_trans ?_ (le_max_right _ _)
    have hRy : R < |y| := lt_of_not_ge hy
    have hfd : 𝓕 (deriv f) y = (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) • 𝓕 f y :=
      congrFun (Real.fourier_deriv hf hdiff hderiv) y
    have hnorm_lhs : ‖𝓕 (deriv f) y‖ ≤ ∫ x : ℝ, ‖deriv f x‖ := by
      rw [Real.fourier_real_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [Circle.norm_smul]
    have hnorm_rhs : ‖(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) • 𝓕 f y‖ =
        (2 * Real.pi * |y|) * ‖𝓕 f y‖ := by
      rw [norm_smul]
      simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hpos : 0 < 2 * Real.pi * R := by positivity
    rw [le_div_iff₀ hpos]
    calc ‖𝓕 f y‖ * (2 * Real.pi * R)
        = (2 * Real.pi * R) * ‖𝓕 f y‖ := mul_comm _ _
      _ ≤ (2 * Real.pi * |y|) * ‖𝓕 f y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRy.le (by positivity))
            (norm_nonneg _)
      _ = ‖𝓕 (deriv f) y‖ := by rw [hfd, hnorm_rhs]
      _ ≤ ∫ x : ℝ, ‖deriv f x‖ := hnorm_lhs
