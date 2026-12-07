import TwelveBitCount
import DimensionWeights
import Mathlib.Analysis.SpecificLimits.Normed
namespace MinkowskiLocalSlopes.Mesh.Blocks.Twelve
open Filter
open scoped Topology
noncomputable abbrev exponent : ℝ:=49/50
noncomputable abbrev branching : ℝ:=885000/256
noncomputable abbrev widthRatio : ℝ:=((2:ℝ)^12)⁻¹
noncomputable def dimensionRatio : ℝ:=branching*widthRatio^exponent

theorem width_pos : 0<widthRatio:=by norm_num [widthRatio]
theorem dimension_pos : 0<dimensionRatio:=by unfold dimensionRatio branching widthRatio;positivity
theorem dimension_lt : dimensionRatio<1 := by
  have integral : (885000:ℕ)^25<256^25*2^294:=by decide +kernel
  have est : (885000:ℝ)^25<256^25*2^294:=by exact_mod_cast integral
  have width : (widthRatio^exponent)^25=((2:ℝ)^294)⁻¹ := by
    rw [widthRatio,Real.inv_rpow (by positivity),inv_pow,←Real.rpow_natCast,
      ←Real.rpow_mul (by positivity),←Real.rpow_natCast (2:ℝ) 12,←Real.rpow_mul (by norm_num)]
    norm_num [exponent]
  have power : dimensionRatio^25<1 := by
    rw [dimensionRatio,mul_pow,width,branching,div_pow]
    rw [←div_eq_mul_inv,div_lt_one (by positivity),div_lt_iff₀ (by positivity)]
    simpa only [mul_comm] using est
  by_contra! bad
  exact (not_lt_of_ge (one_le_pow₀ bad)) power

theorem population : ∀ᶠ m : ℕ in atTop, ((badPrefixes m).card:ℝ)≤branching^m := by
  let r : ℝ:=885000/877270
  have large:=tendsto_pow_const_div_const_pow_of_one_lt 3 (show 1<r by norm_num [r])
  have eventuallySmall:=large.eventually_lt_const (show (0:ℝ)<1/(16*24^3) by norm_num)
  filter_upwards [eventuallySmall,eventually_ge_atTop 1] with m small hm
  have positive : 0<r^m:=pow_pos (by norm_num [r]) _
  have small':=(div_lt_iff₀ positive).mp small
  have scale : 16*24^3*(m:ℝ)^3≤r^m:=by
    norm_num at small' ⊢
    linarith only [small']
  have ge : (1:ℝ) ≤ (m:ℝ):=by exact_mod_cast hm
  have term : (12*(m:ℝ)+12)^3≤(24*m)^3:=by gcongr <;> linarith
  have bound : (poly m:ℝ)≤r^m := by
    unfold poly
    push_cast
    nlinarith only [term,scale]
  have raw : ((badPrefixes m).card:ℝ)*256^m≤(poly m:ℝ)*877270^m:=by exact_mod_cast card_estimate m
  rw [branching,div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ _ := raw
    _ ≤ r^m*877270^m := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by rw [←mul_pow,show r*877270=885000 by norm_num [r]]

theorem width_pow (m : ℕ) : widthRatio^m=1/(2:ℝ)^(12*m) := by rw [widthRatio,inv_pow,←pow_mul,one_div]

theorem weighted_population : ∀ᶠ m : ℕ in atTop, ((badPrefixes m).card:ℝ)*(widthRatio^m)^exponent≤dimensionRatio^m := by
  filter_upwards [population] with m pop
  have sw : (widthRatio^m)^exponent=(widthRatio^exponent)^m := by
    simpa only [←Real.rpow_natCast,←Real.rpow_mul width_pos.le,mul_comm]
  rw [sw,dimensionRatio,mul_pow]
  exact mul_le_mul_of_nonneg_right pop (pow_nonneg (Real.rpow_nonneg width_pos.le _) _)
end MinkowskiLocalSlopes.Mesh.Blocks.Twelve
