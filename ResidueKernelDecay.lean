import CentralFrickePeriod
import Mathlib.Analysis.Complex.Asymptotics
namespace PowerfulEuclid.Theta
open Real HurwitzZeta Asymptotics Filter Topology Set

theorem odd_at_zero (a:UnitAddCircle) (r:ℝ):
    oddKernel a =O[𝓝[>] 0] (fun x:ℝ=>x^r):=by
  have H:=(isStrong_hurwitzOddFEPair a).hf_zero r
  change (fun x:ℝ=>((oddKernel a x:ℝ):ℂ)) =O[𝓝[>] 0] (fun x:ℝ=>x^r) at H
  simpa only [Complex.isBigO_ofReal_left] using H

theorem cos_at_infinity (a:UnitAddCircle):Tendsto (cosKernel a) atTop (𝓝 1):=by
  obtain ⟨p,P,H⟩:=isBigO_atTop_cosKernel_sub a
  have T:Tendsto (fun x:ℝ=>exp (-p*x)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop P)
  have K:=H.trans_tendsto T
  have one:Tendsto (fun _:ℝ=>1) atTop (𝓝 (1:ℝ)):=tendsto_const_nhds
  simpa using K.add one

theorem even_at_zero (a:UnitAddCircle):
    evenKernel a =O[𝓝[>] 0] (fun x:ℝ=>x^(-(1/2:ℝ))):=by
  have A:=isBigO_const_of_tendsto ((cos_at_infinity a).comp tendsto_inv_nhdsGT_zero) (one_ne_zero: (1:ℝ)≠0)
  have H:=(isBigO_refl (fun x:ℝ=>x^(-(1/2:ℝ))) (𝓝[>] 0)).mul A
  apply H.congr' _ _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change x^(-(1/2:ℝ))*cosKernel a x⁻¹=evenKernel a x
    rw [evenKernel_functional_equation,Real.rpow_neg (le_of_lt hx),one_div,one_div]
    rw [one_div]
  · filter_upwards with x;simp

theorem shifted_heat_rapid (a b:UnitAddCircle) (k:ℝ):
    (fun x:ℝ=>oddKernel a x*evenKernel b x) =O[𝓝[>] 0] (fun x:ℝ=>x^k):=by
  apply ((odd_at_zero a (k+1/2)).mul (even_at_zero b)).congr' (EventuallyEq.rfl) _
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x^(k+1/2:ℝ)*x^(-(1/2:ℝ))=x^k
  rw [←Real.rpow_add hx,add_neg_cancel_right]

theorem shifted_heat_zero (a b:UnitAddCircle) :
    Tendsto (fun x:ℝ=>oddKernel a x*evenKernel b x) (𝓝[>] 0) (𝓝 0):=by
  apply (shifted_heat_rapid a b 1).trans_tendsto
  simp only [Real.rpow_one]
  change Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
  exact tendsto_id.mono_left nhdsWithin_le_nhds

#print axioms shifted_heat_rapid
#print axioms shifted_heat_zero
end PowerfulEuclid.Theta
