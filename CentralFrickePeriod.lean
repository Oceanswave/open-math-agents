import BaseCuspPositive
import QuarterFricke
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Set

noncomputable def basePeriod:ℝ:=2*heatPrimitive centralScale
theorem basePeriod_pos:0<basePeriod:=mul_pos (by norm_num) (primitive_pos centralScale_pos)

theorem primitive_reflection {t:ℝ} (tp:0<t):
    heatPrimitive t+heatPrimitive (centralScale^2/t)=basePeriod := by
  let F:=fun x:ℝ=>heatPrimitive x+heatPrimitive (centralScale^2/x)
  have flat (x:ℝ) (xp:0<x):HasDerivAt F 0 x:=by
    have h:=((hasDerivAt_const x (centralScale^2)).div (hasDerivAt_id x) xp.ne')
    have inv:HasDerivAt (fun x:ℝ=>centralScale^2/x) (-(centralScale/x)^2) x:=by
      simpa [Pi.div_def,div_pow,neg_div] using h
    have C:0<centralScale^2/x:=div_pos (sq_pos_of_pos centralScale_pos) xp
    have D:=(primitive_derivative xp).add ((primitive_derivative C).comp x inv)
    have E: -heatValue x+(-heatValue (centralScale^2/x))*(-(centralScale/x)^2)=0:=by
      rw [curve_heat_fricke xp];ring
    rw [←E];exact D
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) tp centralScale_pos
  change F t=basePeriod
  rw [con]
  dsimp [F,basePeriod]
  rw [show centralScale^2/centralScale=centralScale by field_simp [centralScale_pos.ne']]
  ring

theorem base_period_at_zero:Tendsto heatPrimitive (𝓝[>] 0) (𝓝 basePeriod):=by
  have inf:Tendsto (fun x:ℝ=>centralScale^2/x) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos centralScale_pos))
  have constant:Tendsto (fun _:ℝ=>basePeriod) (𝓝[>] 0) (𝓝 basePeriod):=tendsto_const_nhds
  have H:=constant.sub (primitive_zero_at_infinity.comp inf)
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change basePeriod-heatPrimitive (centralScale^2/x)=heatPrimitive x
  linarith only [primitive_reflection hx]

theorem positive_base_radial :
    Tendsto (fun m:ℕ=>∑'n:ℕ,(heatCoeff n/n)*((m:ℝ)/(m+1))^n) atTop (𝓝 basePeriod):=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝 1):=tendsto_natCast_div_add_atTop (1:ℝ)
  have S:Tendsto (fun m=> -log (r m)) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,Real.log_one,neg_zero] using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp R).neg
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have rp:0<r m:=by dsimp [r];positivity
      have lt:r m<1:=(div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
      exact neg_pos.mpr (Real.log_neg rp lt)
  apply (base_period_at_zero.comp S).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply tsum_congr;intro n
  have rp:0<r m:=by dsimp [r];positivity
  change (heatCoeff n/n)*exp (-(-log (r m))*(n:ℝ))=(heatCoeff n/n)*(r m)^n
  rw [neg_neg,mul_comm (log (r m)),Real.exp_nat_mul,Real.exp_log rp]

theorem base_period_unique {s:ℝ}
    (H:Tendsto (fun N:ℕ=>∑n∈Finset.range N,heatCoeff n/n) atTop (𝓝 s)):s=basePeriod:=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall fun m=>?_⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  exact tendsto_nhds_unique ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt H).comp R) positive_base_radial
#print axioms primitive_reflection
#print axioms positive_base_radial
#print axioms base_period_unique
end PowerfulEuclid.CoefficientGrowth.GaussianShells
