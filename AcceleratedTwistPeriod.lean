import SplitTwistFricke
open private PowerfulEuclid.CoefficientGrowth.GaussianShells.envelope from PositiveCentralPeriod
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Set Finset PowerfulEuclid.TwistSymbols

theorem periodic_zero_at_infinity {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (periodicPrimitive w) atTop (𝓝 0):=by
  let C:=∑j:ZMod b,‖w j‖
  let g:=fun (t:ℝ) (n:ℕ)=>w (n:ZMod b)*((heatCoeff n/n)*exp (-t*n):ℝ)
  have each (n:ℕ):Tendsto (fun t=>g t n) atTop (𝓝 (0:ℂ)):=by
    by_cases z:n=0
    · simp [g,z]
    · have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have inf:Tendsto (fun t:ℝ=> -(t*(n:ℝ))) atTop atBot:=tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const N)
      have R:Tendsto (fun t:ℝ=>(heatCoeff n/n)*exp (-t*n)) atTop (𝓝 0):=by
        simpa only [neg_mul,mul_zero,Function.comp_def] using (tendsto_exp_atBot.comp inf).const_mul (heatCoeff n/n)
      simpa only [g,Complex.ofReal_zero,mul_zero,Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp R).const_mul (w (n:ZMod b))
  have bd:∀ᶠ t:ℝ in atTop,∀n:ℕ,‖g t n‖≤C*‖heatCoeff n*exp (-(1:ℝ)*n)‖:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht n
    dsimp only [g]
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (single_le_sum (fun j _=>norm_nonneg (w j)) (mem_univ (n:ZMod b)))
      (PowerfulEuclid.CoefficientGrowth.GaussianShells.envelope n ht) (norm_nonneg _) (sum_nonneg (fun j _=>norm_nonneg (w j)))
  change Tendsto (fun t=>∑'n,g t n) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence ((curve_heat (by norm_num : (0:ℝ)<1)).summable.norm.mul_left C) each bd

theorem twist_primitive_reflection {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) {s:ℝ} (sp:0<s):
    periodicPrimitive (jacChar b) s+periodicPrimitive (jacChar b) ((twistScale b)^2/s)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  let F:=fun s:ℝ=>P s+P (c^2/s)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have flat (s:ℝ) (sp:0<s):HasDerivAt F 0 s:=by
    have inv:HasDerivAt (fun x:ℝ=>c^2/x) (-(c/s)^2) s:=by
      simpa [Pi.div_def,div_pow,neg_div] using ((hasDerivAt_const s (c^2)).div (hasDerivAt_id s) sp.ne')
    have d:=(periodic_primitive_derivative (jacChar b) sp).add
      ((periodic_primitive_derivative (jacChar b) (div_pos (sq_pos_of_pos cp) sp)).scomp s inv)
    have v: -periodicHeat (jacChar b) s+(-(c/s)^2) • (-(periodicHeat (jacChar b) (c^2/s)))=0:=by
      rw [twist_heat_fricke eq sq h t H T sp,Complex.real_smul,Complex.ofReal_neg]
      dsimp only [c];ring
    rw [←v];exact d
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) sp cp
  change F s=2*P c
  rw [con]
  dsimp only [F]
  rw [show c^2/c=c by field_simp [cp.ne'],two_mul]

theorem accelerated_twist_radial_value {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1):
    radialValue (jacChar b)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have inf:Tendsto (fun s:ℝ=>c^2/s) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos cp))
  have R: Tendsto (fun _:ℝ=>2*P c) (𝓝[>] 0) (𝓝 (2*P c)):=tendsto_const_nhds
  have Z:=R.sub ((periodic_zero_at_infinity (jacChar b)).comp inf)
  rw [sub_zero] at Z
  apply tendsto_nhds_unique (primitive_at_cusp (jacChar b))
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with s sp
  change 2*P c-P (c^2/s)=P s
  exact sub_eq_iff_eq_add.mpr (twist_primitive_reflection eq sq h t H T sp).symm
#print axioms periodic_zero_at_infinity
#print axioms twist_primitive_reflection
#print axioms accelerated_twist_radial_value
end PowerfulEuclid.CoefficientGrowth.GaussianShells
