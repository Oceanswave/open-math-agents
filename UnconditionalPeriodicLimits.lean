import WeightedCosetHeat
import Mathlib.Analysis.Complex.RealDeriv
open private PowerfulEuclid.CoefficientGrowth.GaussianShells.envelope from PositiveCentralPeriod
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Finset Filter Topology Set

noncomputable def periodicPrimitive {b:ℕ} (w:ZMod b→ℂ) (t:ℝ):ℂ:=
  ∑'n:ℕ,w (n:ZMod b)*((heatCoeff n/n)*exp (-t*n):ℝ)

private theorem summand_derivative (n:ℕ) (t:ℝ):
    HasDerivAt (fun y:ℝ=>(heatCoeff n/n)*exp (-y*n)) (-(heatCoeff n*exp (-t*n))) t:=by
  by_cases z:n=0
  · subst n;simp [heatCoeff];exact hasDerivAt_const _ _
  have D:=(((hasDerivAt_id t).neg.mul_const (n:ℝ)).exp).const_mul (heatCoeff n/n)
  have eq:(heatCoeff n/n)*(exp (-t*n)*(-1*(n:ℝ)))= -(heatCoeff n*exp (-t*n)):=by field_simp
  rw [←eq];exact D

theorem periodic_primitive_derivative {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    HasDerivAt (periodicPrimitive w) (-(periodicHeat w t)) t:=by
  let C:=∑j:ZMod b,‖w j‖
  have boundW (j:ZMod b):‖w j‖≤C:=single_le_sum (fun k _=>norm_nonneg (w k)) (mem_univ j)
  let g:=fun (n:ℕ) (s:ℝ)=>w (n:ZMod b)*((heatCoeff n/n)*exp (-s*n):ℝ)
  let d:=fun (n:ℕ) (s:ℝ)=>w (n:ZMod b)*((-(heatCoeff n*exp (-s*n))):ℝ)
  have der (n:ℕ) (s:ℝ) (_:s∈Ioi (t/2)):HasDerivAt (g n) (d n s) s:=
    (summand_derivative n s).ofReal_comp.const_mul (w (n:ZMod b))
  have bd (n:ℕ) (s:ℝ) (h:s∈Ioi (t/2)):
      ‖d n s‖≤C*‖heatCoeff n*exp (-(t/2)*n)‖:=by
    dsimp only [d]
    rw [norm_mul,Complex.norm_real,norm_neg]
    apply mul_le_mul (boundW _) _ (norm_nonneg _) ((norm_nonneg (w (n:ZMod b))).trans (boundW (n:ZMod b)))
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) n)])) (abs_nonneg _)
  have bound:=((curve_heat (show 0<t/2 by linarith)).summable.norm).mul_left C
  have at_t:Summable (fun n=>g n t):=by
    apply bound.of_norm_bounded
    intro n
    dsimp only [g];rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (boundW _) (PowerfulEuclid.CoefficientGrowth.GaussianShells.envelope n (by linarith : t/2≤t)) (norm_nonneg _) ((norm_nonneg (w (n:ZMod b))).trans (boundW (n:ZMod b)))
  have H:=hasDerivAt_tsum_of_isPreconnected bound isOpen_Ioi (convex_Ioi _).isPreconnected der bd
    (y₀:=t) (show t∈Ioi (t/2) by simp only [Set.mem_Ioi];linarith) at_t (y:=t) (by simp only [Set.mem_Ioi];linarith)
  have sum:(∑'n,d n t)= -periodicHeat w t:=by
    rw [←(periodic_curve_heat w tp).tsum_eq,←tsum_neg]
    apply tsum_congr;intro n;simp [heatCoeff,d]
  rwa [sum] at H

theorem finite_boundary_of_small_derivative {P H:ℝ→ℂ}
    (der:∀t:ℝ,0<t → HasDerivAt P (H t) t)
    (zero:Tendsto H (𝓝[>] 0) (𝓝 0)):∃L:ℂ,Tendsto P (𝓝[>] 0) (𝓝 L):=by
  have bound:∀ᶠ t in 𝓝[>] (0:ℝ),‖H t‖<1:=zero.norm.eventually_lt_const (by norm_num)
  obtain ⟨a,ap,near⟩:=(nhdsGT_basis (0:ℝ)).mem_iff.mp bound
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,fun ε ep=>?_⟩
  let b:=min a ε
  have bp:0<b:=lt_min ap ep
  refine ⟨P '' Ioo 0 b,Filter.image_mem_map (Ioo_mem_nhdsGT bp),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have D (t:ℝ) (ht:t∈Ioo 0 a):DifferentiableAt ℝ P t:=(der t ht.1).differentiableAt
  have B (t:ℝ) (ht:t∈Ioo 0 a):‖deriv P t‖≤1:=by rw [(der t ht.1).deriv];exact (near ht).le
  have H0:‖P x-P y‖≤1*‖x-y‖:= (convex_Ioo (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le D B
    ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩ ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  rw [dist_eq_norm,one_mul,Real.norm_eq_abs] at *
  exact H0.trans_lt (abs_lt.mpr ⟨by linarith only [hx.1,hy.2,min_le_right a ε],by linarith only [hy.1,hx.2,min_le_right a ε]⟩)

theorem periodic_boundary_limit {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    ∃L:ℂ,Tendsto (periodicPrimitive w) (𝓝[>] 0) (𝓝 L):=by
  apply finite_boundary_of_small_derivative (fun _ h=>periodic_primitive_derivative w h)
  simpa only [neg_zero] using (periodic_heat_zero w).neg
#print axioms periodic_primitive_derivative
#print axioms periodic_boundary_limit
end PowerfulEuclid.CoefficientGrowth.GaussianShells
