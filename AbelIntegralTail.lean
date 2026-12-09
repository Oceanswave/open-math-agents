import OrdinaryDirichletLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace PowerfulEuclid.CoefficientGrowth
open Asymptotics Filter Topology Finset MeasureTheory Complex

theorem integral_tail_of_power_bound {h:ℝ→ℂ} {a:ℝ} (small:a < -1)
    (growth:h =O[atTop] (fun t:ℝ=>t^a)) :
    (fun x:ℝ=>∫t in Set.Ioi x,h t) =O[atTop] (fun x:ℝ=>x^(a+1)) := by
  obtain ⟨C,E⟩:=isBigO_iff.mp growth
  obtain ⟨K,H⟩:=eventually_atTop.mp E
  apply IsBigO.of_bound (C*(-1/(a+1)))
  filter_upwards [eventually_ge_atTop K,eventually_gt_atTop (0:ℝ)] with x xk xp
  have inte:IntegrableOn (fun t:ℝ=>C*t^a) (Set.Ioi x):=(integrableOn_Ioi_rpow_of_lt small xp).const_mul C
  have bound:‖∫ t in Set.Ioi x,h t‖ ≤ ∫t in Set.Ioi x,C*t^a := by
    apply norm_integral_le_of_norm_le inte
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Filter.Eventually.of_forall (fun t ht=>by
      have tx:x<t:=ht
      simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (xp.trans tx) a)] using H t (xk.trans tx.le))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt small xp] at bound
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos xp _)]
  exact bound.trans_eq (by ring)

theorem ordinary_tail_bound {c:ℕ→ℂ} (zero:c 0=0) {r:ℝ} (hr:0≤r) (small:r<1)
    (growth:(fun n:ℕ=>∑k∈Icc 0 n,c k) =O[atTop] (fun n:ℕ=>(n:ℝ)^r)) :
    ∃L:ℂ,(fun n:ℕ=>(∑k∈Icc 0 n,c k/(k:ℂ))-L) =O[atTop] (fun n:ℕ=>(n:ℝ)^(r-1)) := by
  let f:=fun t:ℝ=>(t:ℂ)^(-(1:ℂ))
  let h:=fun t:ℝ=>deriv f t*∑k∈Icc 0 ⌊t⌋₊,c k
  have NZ:-(1:ℂ)≠0:=by norm_num
  have diff:∀t∈Set.Ici (1:ℝ),DifferentiableAt ℝ f t:=fun t ht=>
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' NZ
  have localInt:LocallyIntegrableOn (deriv f) (Set.Ici 1):=by
    exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (s:=-(1:ℂ)) (by norm_num))).locallyIntegrableOn
  have upper:(fun n:ℕ=>f n*∑k∈Icc 0 n,c k) =O[atTop] (fun n:ℕ=>(n:ℝ)^(r-1)):=by
    apply IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-(1:ℂ).re) r _ ?_ growth (by simp)
    exact isBigO_norm_left.mp (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
  have estimate:h =O[atTop] (fun t:ℝ=>t^(r-2)):=by
    apply IsBigO.mul_atTop_rpow_of_isBigO_rpow (-((1:ℂ)+1).re) r _ ?_ ?_ (by norm_num)
    · simpa [f,-neg_add_rev,neg_add'] using! isBigO_deriv_ofReal_cpow_const_atTop (-(1:ℂ))
    · exact (growth.comp_tendsto tendsto_nat_floor_atTop).trans (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
  have exponent:r-2 < -1:=by linarith
  have tail:(fun n:ℕ=>∫t in Set.Ioi (n:ℝ),h t) =O[atTop] (fun n:ℕ=>(n:ℝ)^(r-1)):=by
    simpa only [show r-2+1=r-1 by ring] using (integral_tail_of_power_bound exponent estimate).natCast_atTop
  have intg:IntegrableAtFilter (fun t:ℝ=>t^(r-2)) atTop:=integrableAtFilter_rpow_atTop_iff.mpr exponent
  have full:IntegrableOn h (Set.Ioi 1):= Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
    ((locallyIntegrableOn_mul_sum_Icc c zero_le_one localInt).integrableOn_of_isBigO_atTop estimate intg)
  refine ⟨-(∫t in Set.Ioi (1:ℝ),h t),?_⟩
  apply (upper.add tail).congr' _ (EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn':(1:ℝ)≤n:=by exact_mod_cast hn
  have X:=sum_mul_eq_sub_integral_mul₀' (f:=f) c zero n (fun t ht=>diff _ ht.1)
    (localInt.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc)
  have J:=intervalIntegral.integral_Ioi_sub_Ioi full hn'
  rw [intervalIntegral.integral_of_le hn'] at J
  have eq:(∑k∈Icc 0 n,c k/(k:ℂ)) = f n*(∑k∈Icc 0 n,c k)-(∫t in Set.Ioc (1:ℝ) n,h t):=by
    simpa only [f,cpow_neg_one,div_eq_mul_inv,mul_comm (c _),ofReal_natCast,h] using X
  rw [eq]
  linear_combination -J

#print axioms integral_tail_of_power_bound
#print axioms ordinary_tail_bound
end PowerfulEuclid.CoefficientGrowth
