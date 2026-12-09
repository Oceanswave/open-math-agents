import GaussianHeatTrace
import CuspHeckeOrbit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Set

noncomputable def heatCoeff (n:ℕ):ℝ:=((baseCurve ℚ).LFunction n:ℝ)
noncomputable def heatPrimitive (t:ℝ):ℝ:=∑'n:ℕ,(heatCoeff n/n)*exp (-t*n)

private theorem envelope (n:ℕ) {s t:ℝ} (st:s≤t):
    ‖(heatCoeff n/n)*exp (-t*n)‖≤‖heatCoeff n*exp (-s*n)‖:=by
  by_cases z:n=0
  · simp [z]
  have N:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  simp only [norm_mul,Real.norm_eq_abs,abs_div,Nat.abs_cast,abs_of_pos (exp_pos _)]
  apply mul_le_mul _ (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right st (Nat.cast_nonneg (α:=ℝ) n)])) (exp_pos _).le (abs_nonneg _)
  exact div_le_self (abs_nonneg _) N

private theorem summable_primitive {t:ℝ} (tp:0<t):
    Summable (fun n:ℕ=>(heatCoeff n/n)*exp (-t*n)) :=
  (curve_heat tp).summable.norm.of_norm_bounded (fun n=>envelope n (le_refl t))

theorem primitive_derivative {t:ℝ} (tp:0<t) :
    HasDerivAt heatPrimitive (-heatValue t) t:=by
  let g:=fun (n:ℕ) (s:ℝ)=>(heatCoeff n/n)*exp (-s*n)
  let d:=fun (n:ℕ) (s:ℝ)=> -(heatCoeff n*exp (-s*n))
  have deriv (n:ℕ) (s:ℝ) (_:s∈Ioi (t/2)):HasDerivAt (g n) (d n s) s:=by
    by_cases z:n=0
    · subst n;simp [g,d,heatCoeff];exact hasDerivAt_const _ _
    · have v:=(((hasDerivAt_id s).neg.mul_const (n:ℝ)).exp).const_mul (heatCoeff n/n)
      have eq:(heatCoeff n/n)*(exp (-s*n)*(-1*(n:ℝ)))= -(heatCoeff n*exp (-s*n)):=by
        field_simp
      change HasDerivAt (fun y:ℝ=>heatCoeff n/n*exp (-y*n)) (-(heatCoeff n*exp (-s*n))) s
      rw [←eq]
      exact v
  have bd (n:ℕ) (s:ℝ) (w:s∈Ioi (t/2)):
      ‖d n s‖≤‖heatCoeff n*exp (-(t/2)*n)‖:=by
    simp only [d,norm_neg,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right w.le (Nat.cast_nonneg (α:=ℝ) n)])) (abs_nonneg _)
  have bound:= (curve_heat (show 0<t/2 by linarith)).summable.norm
  have H:=hasDerivAt_tsum_of_isPreconnected bound isOpen_Ioi (convex_Ioi _).isPreconnected deriv bd
    (y₀:=t) (show t∈Ioi (t/2) by simp only [mem_Ioi];linarith) (summable_primitive tp) (y:=t) (by simp only [mem_Ioi];linarith)
  have sum:(∑'n,d n t)= -heatValue t:=by rw [←(curve_heat tp).tsum_eq,←tsum_neg];rfl
  rwa [sum] at H

theorem primitive_decreasing : StrictAntiOn heatPrimitive (Ioi 0):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun t tp=>(primitive_derivative tp).continuousAt.continuousWithinAt
  · intro t tp
    rw [interior_Ioi] at tp
    rw [(primitive_derivative tp).deriv]
    exact neg_neg_of_pos (heat_pos tp)

theorem primitive_zero_at_infinity:Tendsto heatPrimitive atTop (𝓝 0):=by
  let v:=fun (t:ℝ) (n:ℕ)=>(heatCoeff n/n)*exp (-t*n)
  have each (n:ℕ):Tendsto (fun t=>v t n) atTop (𝓝 (0:ℝ)):=by
    by_cases z:n=0
    · simp [z,v]
    · have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have inf:Tendsto (fun t:ℝ=> -(t*(n:ℝ))) atTop atBot:=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const N)
      simpa only [v,neg_mul,mul_zero,Function.comp_def] using
        (tendsto_exp_atBot.comp inf).const_mul (heatCoeff n/n)
  have bd:∀ᶠ t:ℝ in atTop,∀n:ℕ,‖v t n‖≤‖heatCoeff n*exp (-(1:ℝ)*n)‖:=
    (eventually_ge_atTop 1).mono fun t ht n=>envelope n ht
  change Tendsto (fun t=>∑'n,v t n) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (curve_heat (by norm_num : (0:ℝ)<1)).summable.norm each bd

theorem primitive_pos {t:ℝ} (tp:0<t):0<heatPrimitive t:=by
  have bound:0≤heatPrimitive (t+1):=le_of_tendsto primitive_zero_at_infinity
    ((eventually_gt_atTop (t+1)).mono (fun s hs=>(primitive_decreasing (by linarith : 0<t+1) (by linarith : 0<s) hs).le))
  exact bound.trans_lt (primitive_decreasing tp (by linarith : 0<t+1) (by linarith))
#print axioms primitive_pos
end PowerfulEuclid.CoefficientGrowth.GaussianShells
