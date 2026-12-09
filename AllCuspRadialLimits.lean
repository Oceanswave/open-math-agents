import UnconditionalPeriodicLimits
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Finset Filter Topology Set PowerfulEuclid.RadialLimits

noncomputable def radialValue {b:ℕ} (w:ZMod b→ℂ):ℂ:=limUnder (𝓝[>] 0) (periodicPrimitive w)
theorem primitive_at_cusp {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (periodicPrimitive w) (𝓝[>] 0) (𝓝 (radialValue w)):=tendsto_nhds_limUnder (periodic_boundary_limit w)

theorem all_radial_cusps {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (fun m:ℕ=>∑'n:ℕ,w (n:ZMod b)*seriesTerm n*((m:ℂ)/(m+1))^n) atTop (𝓝 (radialValue w)):=by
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
  apply ((primitive_at_cusp w).comp S).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply tsum_congr;intro n
  have rp:0<r m:=by dsimp [r];positivity
  change w _*((heatCoeff n/n)*exp (-(-log (r m))*(n:ℝ)):ℝ)=w _*seriesTerm n*((m:ℂ)/(m+1))^n
  rw [neg_neg,mul_comm (log (r m)),Real.exp_nat_mul,Real.exp_log rp]
  simp [seriesTerm,heatCoeff,r,mul_assoc]

theorem all_square_cutoffs {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (fun m:ℕ=>∑n∈range ((m+1)^2),w (n:ZMod b)*seriesTerm n*((m:ℂ)/(m+1))^n) atTop (𝓝 (radialValue w)):=by
  let c:=fun n:ℕ=>w (n:ZMod b)*seriesTerm n
  let C:=∑j:ZMod b,‖w j‖
  have Cp:0≤C:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have B (n:ℕ) (pn:0<n):‖c n‖≤C*(n:ℝ)^0:=by
    have N:0<(n:ℝ):=by exact_mod_cast pn
    have bound:‖seriesTerm n‖≤1:=by
      rw [seriesTerm,norm_div,Complex.norm_natCast]
      exact (div_le_one N).mpr (linear_growth n)
    have W:‖w (n:ZMod b)‖≤C:=single_le_sum (fun k _=>norm_nonneg (w k)) (mem_univ _)
    simpa [c] using mul_le_mul W bound (norm_nonneg _) Cp
  have full:Tendsto (fun m=>∑'n,damped c m n) atTop (𝓝 (radialValue w)):=by
    simpa [damped,radius,c] using all_radial_cusps w
  have diff:=full.sub (tail_tends_to_zero Cp B)
  rw [sub_zero] at diff
  apply diff.congr
  intro m
  have e:=finite_plus_tail Cp B m
  rw [←e,add_sub_cancel_right]
  simp [damped,radius,c,length]

theorem normalized_zero_character (b:ℕ) [NeZero b]:
    radialValue (fun _:ZMod b=>1)=(basePeriod:ℂ):=by
  have h:=all_radial_cusps (fun _:ZMod b=>1)
  have S:=(Complex.continuous_ofReal.tendsto _).comp positive_base_radial
  apply tendsto_nhds_unique h
  apply S.congr
  intro m
  change (↑(∑' n:ℕ,heatCoeff n/n*((m:ℝ)/(m+1))^n):ℂ)=_
  rw [Complex.ofReal_tsum]
  apply tsum_congr;intro n
  simp [seriesTerm,heatCoeff]
#print axioms all_radial_cusps
#print axioms all_square_cutoffs
#print axioms normalized_zero_character
end PowerfulEuclid.CoefficientGrowth.GaussianShells
