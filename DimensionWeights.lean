import RareNull
import Mathlib.Topology.MetricSpace.HausdorffDimension
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set Finset Filter MeasureTheory
open scoped ENNReal

noncomputable abbrev exponent : ℝ := 811007/811008
noncomputable def branching : ℝ := 2047^66/(31*32^65)
noncomputable def widthRatio : ℝ := ((2:ℝ)^396)⁻¹
noncomputable def dimensionRatio : ℝ := branching*widthRatio^exponent

theorem exponent_bounds : 0<exponent ∧ exponent<1 := by norm_num [exponent]
theorem width_pos : 0<widthRatio := by unfold widthRatio;positivity
theorem dimension_pos : 0<dimensionRatio := by unfold dimensionRatio branching widthRatio;positivity
theorem dimension_lt : dimensionRatio<1 := by
  have integral : (2047^66:ℕ)^2048 < (31*32^65)^2048*2^811007 := by decide +kernel
  have est : (2047^66:ℝ)^2048 < (31*32^65)^2048*2^811007 := by exact_mod_cast integral
  have width : (widthRatio^exponent)^2048=((2:ℝ)^811007)⁻¹ := by
    rw [widthRatio,Real.inv_rpow (by positivity),inv_pow,←Real.rpow_natCast,
      ←Real.rpow_mul (by positivity),←Real.rpow_natCast (2:ℝ) 396,←Real.rpow_mul (by norm_num)]
    norm_num [exponent]
  have power : dimensionRatio^2048<1 := by
    rw [dimensionRatio,mul_pow,width,branching,div_pow]
    rw [←div_eq_mul_inv,div_lt_one (by positivity),div_lt_iff₀ (by positivity)]
    simpa only [mul_comm] using est
  by_contra! bad
  exact (not_lt_of_ge (one_le_pow₀ bad)) power

theorem population (i : Fin 64) (B : ℕ) : ((rarePrefixes i B).card:ℝ)≤branching^B := by
  rw [branching,div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast rare_prefix_card i B

theorem width_pow (B : ℕ) : widthRatio^B=1/(2:ℝ)^(396*B) := by
  rw [widthRatio,inv_pow,←pow_mul,one_div]

theorem weighted_population (i : Fin 64) (B : ℕ) :
    ((rarePrefixes i B).card:ℝ)*(widthRatio^B)^exponent≤dimensionRatio^B := by
  have sw : (widthRatio^B)^exponent=(widthRatio^exponent)^B := by
    simpa only [←Real.rpow_natCast,←Real.rpow_mul width_pos.le,mul_comm] 
  rw [sw,dimensionRatio,mul_pow]
  exact mul_le_mul_of_nonneg_right (population i B) (pow_nonneg (Real.rpow_nonneg width_pos.le _) _)
end MinkowskiLocalSlopes.Mesh.Blocks

