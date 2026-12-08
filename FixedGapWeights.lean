import FixedGapSplitting
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set

noncomputable abbrev fixedExponent:ℝ:=31/32
noncomputable abbrev fixedShrink:ℝ:=15019/15360

theorem split_weights {x y t:ℝ} (hx:0≤x) (hy:0≤y) (ht:0≤t) (span:x+y≤fixedShrink*t):
    x^fixedExponent+y^fixedExponent≤t^fixedExponent:=by
  have ep:0≤fixedExponent:=by norm_num [fixedExponent]
  have hp:0≤fixedShrink/2:=by norm_num [fixedShrink]
  have weight:(fixedShrink/2)^fixedExponent≤(1/2:ℝ):=by
    apply le_of_pow_le_pow_left₀ (n:=32) (by decide) (by norm_num)
    rw [←Real.rpow_mul_natCast hp,show fixedExponent*(32:ℕ)=31 by norm_num [fixedExponent]]
    norm_num [fixedShrink,Real.rpow_natCast]
  have con:=(Real.concaveOn_rpow ep (by norm_num [fixedExponent])).2 (show x∈Ici (0:ℝ) from hx) (show y∈Ici (0:ℝ) from hy)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  simp only [smul_eq_mul] at con
  have mid:(x+y)/2=(1/2:ℝ)*x+1/2*y:=by ring
  have order_:((x+y)/2)^fixedExponent≤(fixedShrink/2*t)^fixedExponent:=
    Real.rpow_le_rpow (by positivity) (by rw [show fixedShrink/2*t=(fixedShrink*t)/2 by ring];gcongr) ep
  have pos:0≤t^fixedExponent:=Real.rpow_nonneg ht _
  rw [Real.mul_rpow hp ht] at order_
  rw [mid] at order_
  nlinarith only [con,order_,mul_le_mul_of_nonneg_right weight pos]

theorem singleton_weight {x t:ℝ} (hx:0≤x) (ht:1≤t) (bound:x≤fixedShrink*t):
    1+64*x^fixedExponent≤64*t^fixedExponent:=by
  have ep:0≤fixedExponent:=by norm_num [fixedExponent]
  have kp:0≤fixedShrink:=by norm_num [fixedShrink]
  have tp:0≤t:=by linarith only [ht]
  have weight:fixedShrink^fixedExponent≤(63/64:ℝ):=by
    apply le_of_pow_le_pow_left₀ (n:=32) (by decide) (by norm_num)
    rw [←Real.rpow_mul_natCast kp,show fixedExponent*(32:ℕ)=31 by norm_num [fixedExponent]]
    norm_num [fixedShrink,Real.rpow_natCast]
  have big:1≤t^fixedExponent:=Real.one_le_rpow ht ep
  have compare:=Real.rpow_le_rpow hx bound ep
  rw [Real.mul_rpow kp tp] at compare
  nlinarith only [big,compare,mul_le_mul_of_nonneg_right weight (Real.rpow_nonneg tp fixedExponent)]

#print axioms split_weights
#print axioms singleton_weight
end MinkowskiSeparation.MixedGrowth.Chords

