import OMAStatements.S_mo_461305

-- Credit: @Oceanswave

/-!
Proof of `mo-461305`: For a finite mixture `∑ i, ENNReal.ofReal (w i) • gaussianReal 0 (v i)`
with `w i ≥ 0`, `∑ i, w i = 1`, and `v i > 0`, Bochner integral linearity and `charFun_gaussianReal`
give `charFun (mixture w v) t = ∑ i, w i * Real.exp (-v i * t ^ 2 / 2)` as a real number in `ℂ`.
Thus its imaginary part vanishes, its real part is strictly decreasing on `(0, ∞)` since some
`w i₀ > 0`, and it tends to `0` at `∞`.
-/

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_461305
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  have hcf : ∀ t : ℝ, charFun (mixture w v) t =
      ((∑ i, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) := by
    intro t
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          (ENNReal.ofReal (w i) • gaussianReal 0 (v i)) := by
      intro i _
      refine (Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun x => ?_)).smul_measure ENNReal.ofReal_ne_top
      rw [← Complex.ofReal_mul]
      exact (Complex.norm_exp_ofReal_mul_I (t * x)).le
    rw [charFun_apply_real, mixture, integral_finsetSum_measure hint, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), ← charFun_apply_real,
      charFun_gaussianReal, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]
    refine congrArg ((w i : ℂ) * ·) (congrArg Complex.exp ?_)
    push_cast
    ring
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [hcf t, Complex.ofReal_im]
  · have hpos : ∃ i₀ : Fin n, 0 < w i₀ := by
      by_contra h
      push Not at h
      have h0 : ∀ i : Fin n, w i = 0 := fun i => le_antisymm (h i) (hw i)
      have hs0 : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ => h0 i
      linarith
    obtain ⟨i₀, hi₀⟩ := hpos
    intro s hs t _ hst
    dsimp only
    rw [hcf s, hcf t, Complex.ofReal_re, Complex.ofReal_re]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hvi : (0 : ℝ) < (v i : ℝ) := NNReal.coe_pos.mpr (hv i)
      have hexp : Real.exp (-((v i : ℝ) * t ^ 2 / 2)) < Real.exp (-((v i : ℝ) * s ^ 2 / 2)) := by
        apply Real.exp_lt_exp.mpr
        have hs0 : (0 : ℝ) < s := hs
        have hsq : s ^ 2 < t ^ 2 := by nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_left hexp.le (hw i)
    · have hvi : (0 : ℝ) < (v i₀ : ℝ) := NNReal.coe_pos.mpr (hv i₀)
      have hexp : Real.exp (-((v i₀ : ℝ) * t ^ 2 / 2)) < Real.exp (-((v i₀ : ℝ) * s ^ 2 / 2)) := by
        apply Real.exp_lt_exp.mpr
        have hs0 : (0 : ℝ) < s := hs
        have hsq : s ^ 2 < t ^ 2 := by nlinarith
        nlinarith
      exact mul_lt_mul_of_pos_left hexp hi₀
  · have hreal : Tendsto (fun t : ℝ => ∑ i : Fin n, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)))
        atTop (𝓝 0) := by
      have hsum0 : (∑ _i : Fin n, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← hsum0]
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have h1 : Tendsto (fun t : ℝ => ((v i : ℝ) / 2) * t * t) atTop atTop :=
        Tendsto.atTop_mul_atTop₀
          ((tendsto_const_mul_atTop_of_pos (half_pos (NNReal.coe_pos.mpr (hv i)))).mpr tendsto_id)
          tendsto_id
      have h2 : Tendsto (fun t : ℝ => Real.exp (-((v i : ℝ) * t ^ 2 / 2))) atTop (𝓝 0) := by
        have heq : (fun t : ℝ => Real.exp (-((v i : ℝ) * t ^ 2 / 2))) =
            fun t => Real.exp (-(((v i : ℝ) / 2) * t * t)) :=
          funext fun t => congrArg Real.exp (by ring)
        rw [heq]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa using h2.const_mul (w i)
    have hfun : charFun (mixture w v) =
        fun t => ((∑ i : Fin n, w i * Real.exp (-((v i : ℝ) * t ^ 2 / 2)) : ℝ) : ℂ) :=
      funext hcf
    rw [hfun, ← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
