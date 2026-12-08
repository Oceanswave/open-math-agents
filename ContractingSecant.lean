import MixedReturnSign
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.Jump

theorem order_of_contraction {s:Box} {w:Word} {z u:ℝ} {F:ℝ→ℝ} (zp:0 ≤ z) (up:0 ≤ u)
    (bp:0 < s.b) (bm:0 < s.m) (cp:0 < (w.act s).b) (wp:0 < w.m)
    (one:SecantSupport F s z) (two:SecantSupport F (w.act s) u)
    (Z:(weight (w.act s) z/weight s z)^2 < (w.m:ℝ))
    (U:(weight (w.act s) u/weight s u)^2 < (w.m:ℝ)):u ≤ z:=by
  have wz:0 < weight s z:=by unfold weight;positivity
  have wu:0 < weight s u:=by unfold weight;positivity
  have tz:0 < weight (w.act s) z:=by unfold weight;positivity
  have tu:0 < weight (w.act s) u:=by unfold weight;positivity
  have sq:=Real.sq_sqrt (by positivity : 0 ≤ (w.m:ℝ))
  have az:weight (w.act s) z < Real.sqrt (w.m:ℝ)*weight s z:=(div_lt_iff₀ wz).mp
    ((sq_lt_sq₀ (div_pos tz wz).le (Real.sqrt_nonneg _)).mp (by rwa [sq]))
  have au:weight (w.act s) u < Real.sqrt (w.m:ℝ)*weight s u:=(div_lt_iff₀ wu).mp
    ((sq_lt_sq₀ (div_pos tu wu).le (Real.sqrt_nonneg _)).mp (by rwa [sq]))
  apply secant_order up zp two one
  apply (div_lt_div_iff₀ (mul_pos wu wz) (mul_pos tu tz)).mpr
  have part:=mul_lt_mul_of_pos_right au tz
  have whole:=mul_le_mul_of_nonneg_left az.le (mul_nonneg (Real.sqrt_nonneg (w.m:ℝ)) wu.le)
  have goal_:weight (w.act s) u*weight (w.act s) z < (w.m:ℝ)*(weight s u*weight s z):=by
    nlinarith only [part,whole,congrArg (fun t=>t*(weight s u*weight s z)) sq]
  change (s.m:ℝ)*_ < ((s.m*w.m:ℕ):ℝ)*_
  rw [Nat.cast_mul,mul_assoc]
  exact mul_lt_mul_of_pos_left goal_ (by exact_mod_cast bm)
#print axioms order_of_contraction
end MinkowskiSeparation.MixedGrowth.Chords

