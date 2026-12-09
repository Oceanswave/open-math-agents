import GoldenExtremalLaw
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open Real Set Filter Topology OMA.S_oeis_a048820

theorem cost_asymptotic:Tendsto (fun q:ℕ=>extremalCost q/log q) atTop (𝓝 goldenCoefficient):=by
  let l:=fun q:ℕ=>log (q:ℝ)
  let u:=fun q:ℕ=>goldenCoefficient*l q+7
  have L:Tendsto l atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have invL:Tendsto (fun q=>1/l q) atTop (𝓝 0):=by simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp L)
  have U:Tendsto u atTop atTop:=(L.const_mul_atTop golden_coefficient_pos).atTop_add tendsto_const_nhds
  have constant:Tendsto (fun _:ℕ=>goldenCoefficient) atTop (𝓝 goldenCoefficient):=tendsto_const_nhds
  have ratio:Tendsto (fun q=>u q/l q) atTop (𝓝 goldenCoefficient):=by
    have S:=constant.add (invL.const_mul 7)
    rw [mul_zero,add_zero] at S
    apply S.congr'
    filter_upwards [L.eventually_gt_atTop 0] with q h
    dsimp only [u]
    field_simp [h.ne']
  have little:Tendsto (fun q=>log (u q)/u q) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp U
  have small:Tendsto (fun q=>log (u q)/l q) atTop (𝓝 0):=by
    have S:=little.mul ratio;rw [zero_mul] at S;apply S.congr'
    filter_upwards [U.eventually_gt_atTop 0] with q h
    change log (u q)/u q*(u q/l q)=log (u q)/l q
    field_simp [h.ne']
  have Z:=((constant.add ((small.div_const (log 2)).const_mul 2)).add (invL.const_mul 13))
  rw [zero_div,mul_zero,add_zero,mul_zero,add_zero] at Z
  apply Z.congr'
  filter_upwards [L.eventually_gt_atTop 0] with q h
  change goldenCoefficient+2*(log (u q)/l q/log 2)+13*(1/l q)=extremalCost q/log q
  change _ = (goldenCoefficient*l q+2*(log (u q)/log 2)+13)/l q
  field_simp [h.ne']

theorem eventual_extremal_gap {x:ℝ} (sep:Separated x) {C:ℝ} (above:goldenCoefficient<C):
    ∀ᶠ q:ℕ in atTop,∀ p:ℕ,0<p → p<q → p.Coprime q → (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) →
      1 ≤ C*log q*(q:ℝ)^2*|x-(p:ℝ)/q| := by
  filter_upwards [cost_asymptotic.eventually_lt_const above,eventually_gt_atTop 1] with q small qp
  intro p pp pq co win
  have L:0<log (q:ℝ):=log_pos (by exact_mod_cast qp)
  have comp:extremalCost q ≤ C*log q:=((div_lt_iff₀ L).mp small).le
  exact (golden_separation sep pp pq co win).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right comp (sq_nonneg _)) (abs_nonneg _))

#print axioms cost_asymptotic
#print axioms eventual_extremal_gap
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
