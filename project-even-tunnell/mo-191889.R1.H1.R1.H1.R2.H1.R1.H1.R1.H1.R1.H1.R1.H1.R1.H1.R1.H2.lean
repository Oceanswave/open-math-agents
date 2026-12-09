import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Abel summation for complex coefficient sequences. Credit: @Oceanswave. -/
/-
The Abel integral estimates use the argument of Xavier Roblot,
Mathlib.NumberTheory.LSeries.SumCoeff (Apache 2.0).
-/
namespace PowerfulEuclid.CoefficientGrowth
open Asymptotics Filter Topology Finset MeasureTheory Complex

theorem ordinary_of_partial_sums {c:ℕ→ℂ} (zero:c 0=0) {r:ℝ} (hr:0≤r)
    (growth:(fun n:ℕ=>∑k∈Icc 0 n,c k) =O[atTop] (fun n:ℕ=>(n:ℝ)^r))
    (s:ℂ) (hs:r<s.re):
    ∃L:ℂ,Tendsto (fun n:ℕ=>∑k∈range n,(k:ℂ)^(-s)*c k) atTop (𝓝 L):=by
  let w:=fun x:ℝ=>(x:ℂ)^(-s)
  have nonneg:0<s.re:=hr.trans_lt hs
  have nonzero:-s≠0:=neg_ne_zero.mpr (ne_zero_of_re_pos nonneg)
  have diff:∀t∈Set.Ici (1:ℝ),DifferentiableAt ℝ w t:=fun t ht=>
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' nonzero
  have localInt:LocallyIntegrableOn (deriv w) (Set.Ici 1):=by
    exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by simpa using nonneg))).locallyIntegrableOn
  have vanish:Tendsto (fun n:ℕ=>w n*∑k∈Icc 0 n,c k) atTop (𝓝 0):=by
    have decay:Tendsto (fun n:ℕ=>(n:ℝ)^(-(s.re-r))) atTop (𝓝 0):=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    apply (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _ ?_ growth (by linarith)).trans_tendsto decay
    exact isBigO_norm_left.mp (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
  let e:= -(s.re+1)+r
  have estimate:(fun t:ℝ=>deriv w t*∑k∈Icc 0 ⌊t⌋₊,c k) =O[atTop] (fun t:ℝ=>t^e):=by
    apply IsBigO.mul_atTop_rpow_of_isBigO_rpow (-(s+1).re) r _ ?_ ?_ (by simp [e])
    · simpa [w,-neg_add_rev,neg_add'] using! isBigO_deriv_ofReal_cpow_const_atTop (-s)
    · exact (growth.comp_tendsto tendsto_nat_floor_atTop).trans (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
  have intg:IntegrableAtFilter (fun t:ℝ=>t^e) atTop:=integrableAtFilter_rpow_atTop_iff.mpr (by dsimp [e];linarith)
  have lim:=tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f:=w) (l:=0) c zero diff localInt vanish estimate intg
  refine ⟨0 - ∫ t in Set.Ioi (1:ℝ),deriv w t*∑k∈Icc 0 ⌊t⌋₊,c k,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [Nat.range_succ_eq_Icc_zero,w,Complex.ofReal_natCast] using lim

theorem ordinary_at_one {c:ℕ→ℂ} (zero:c 0=0) {r:ℝ} (hr:0≤r) (small:r<1)
    (growth:(fun n:ℕ=>∑k∈Icc 0 n,c k) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)):
    ∃L:ℂ,Tendsto (fun n:ℕ=>∑k∈range n,c k/(k:ℂ)) atTop (𝓝 L):=by
  obtain ⟨L,lim⟩:=ordinary_of_partial_sums zero hr growth 1 (by simpa using small)
  refine ⟨L,lim.congr (fun n=>sum_congr rfl (fun k _=>?_))⟩
  simp [cpow_neg_one,div_eq_mul_inv,mul_comm]

end PowerfulEuclid.CoefficientGrowth
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2:=by
  intro c z r hr lt growth
  exact PowerfulEuclid.CoefficientGrowth.ordinary_at_one z hr lt growth
