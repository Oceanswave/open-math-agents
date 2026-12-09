import PositiveCentralPeriod
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Finset Set

theorem real_base_sum_pos {s:ℝ}
    (H:Tendsto (fun N:ℕ=>∑n∈range N,heatCoeff n/n) atTop (𝓝 s)):0<s:=by
  let h:=fun m:ℕ=>(1:ℝ)/((m:ℝ)+1)
  let r:=fun m:ℕ=>exp (-(h m))
  have hp (m:ℕ):0<h m:=by dsimp [h];positivity
  have hl (m:ℕ):h m≤1:=by
    apply (div_le_one (by positivity : 0<(m:ℝ)+1)).mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have h0:Tendsto h atTop (𝓝 0):=by
    apply tendsto_one_div_add_atTop_nhds_zero_nat
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun m=>?_)⟩
    · simpa [r,Function.comp_def] using (Real.continuous_exp.tendsto _).comp h0.neg
    · exact (exp_lt_one_iff).mpr (neg_lt_zero.mpr (hp m))
  have Abel:=(Real.tendsto_tsum_powerSeries_nhdsWithin_lt H).comp R
  have L:Tendsto (fun m=>heatPrimitive (h m)) atTop (𝓝 s):=by
    apply Abel.congr;intro m;apply tsum_congr;intro n
    dsimp [heatPrimitive,r,Function.comp_def]
    rw [←Real.exp_nat_mul];ring_nf
  exact (primitive_pos (t:=1) (by norm_num)).trans_le
    (le_of_tendsto_of_tendsto' tendsto_const_nhds L (fun m=>primitive_decreasing.antitoneOn (hp m) (by norm_num : (0:ℝ)<1) (hl m)))

theorem base_cusp_positive (est:halfDiskEstimate) (b:ℕ) [NeZero b] :
    0 < (periodValue (cuspWeight b 0)).re ∧ (periodValue (cuspWeight b 0)).im=0 := by
  have S:=(cusp_ordinary_and_radial est b 0).1
  have E (N:ℕ):weightedSum (cuspWeight b 0) N=((∑n∈range N,heatCoeff n/n:ℝ):ℂ):=by
    simp [weightedSum,cuspWeight,heatCoeff,seriesTerm,Complex.ofReal_sum]
  have A:=(Complex.continuous_re.tendsto _).comp S
  have B:=(Complex.continuous_im.tendsto _).comp S
  simp only [Function.comp_def,E,Complex.ofReal_re,Complex.ofReal_im] at A B
  exact ⟨real_base_sum_pos A,tendsto_nhds_unique B tendsto_const_nhds⟩
#print axioms real_base_sum_pos
#print axioms base_cusp_positive
end PowerfulEuclid.CoefficientGrowth.GaussianShells
