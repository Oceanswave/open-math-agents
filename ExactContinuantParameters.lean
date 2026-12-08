import RunContinuantGrowth
namespace MinkowskiSeparation.RunGrowth.Continuant

noncomputable def lambda:ℝ:=2+Real.sqrt 3
noncomputable def sharpRate:ℝ:=lambda^((6:ℝ)⁻¹)
noncomputable def tSlope:ℝ:=(Real.sqrt 3-1)/2
noncomputable def uSlope:ℝ:=(1+tSlope)/sharpRate^2
noncomputable def vSlope:ℝ:=1/sharpRate^2

theorem root_six:sharpRate^6=lambda:=by
  simpa [sharpRate] using Real.rpow_inv_natCast_pow (n:=6) (show 0 ≤ lambda by unfold lambda;positivity) (by decide)

theorem exact_slopes:
    uSlope*sharpRate^2=1+tSlope ∧ vSlope*sharpRate^2=1 ∧
    2*uSlope+vSlope=sharpRate^4 ∧ uSlope=sharpRate^4*tSlope:=by
  have ap:0 < sharpRate:=by unfold sharpRate;apply Real.rpow_pos_of_pos;unfold lambda;positivity
  have lam:lambda=3+2*tSlope:=by unfold lambda tSlope;ring
  have rel:lambda*tSlope=1+tSlope:=by
    unfold lambda tSlope
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have div1:uSlope*sharpRate^2=1+tSlope:=by unfold uSlope;field_simp
  have div2:vSlope*sharpRate^2=1:=by unfold vSlope;field_simp
  refine ⟨div1,div2,?_,?_⟩
  · apply (mul_left_inj' (pow_pos ap 2).ne').mp
    calc
      (2*uSlope+vSlope)*sharpRate^2=2*(1+tSlope)+1:=by linear_combination 2*div1+div2
      _ = lambda:=by linarith only [lam]
      _ = sharpRate^4*sharpRate^2:=by rw [←root_six];ring
  · apply (mul_left_inj' (pow_pos ap 2).ne').mp
    rw [div1,←rel,←root_six];ring

theorem parameter_intervals:
    (124544/100000:ℝ) ≤ sharpRate ∧ sharpRate ≤ 124546/100000 ∧
    (3660/10000:ℝ) ≤ tSlope ∧ tSlope ≤ 3661/10000 ∧
    (8805/10000:ℝ) ≤ uSlope ∧ uSlope ≤ 8808/10000 ∧
    (6445/10000:ℝ) ≤ vSlope ∧ vSlope ≤ 6449/10000:=by
  have ls:(173205/100000:ℝ) ≤ Real.sqrt 3:=by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have us:Real.sqrt 3 ≤ 173206/100000:=by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have ap:0 < sharpRate:=by unfold sharpRate;apply Real.rpow_pos_of_pos;unfold lambda;positivity
  have low:(124544/100000:ℝ) ≤ sharpRate:=by
    by_contra! h
    have pow_:=pow_lt_pow_left₀ h ap.le (by decide : 6≠0)
    rw [root_six] at pow_;unfold lambda at pow_;norm_num at pow_;linarith only [pow_,ls]
  have high:sharpRate ≤ 124546/100000:=by
    by_contra! h
    have pow_:=pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 124546/100000) (by decide : 6≠0)
    rw [root_six] at pow_;unfold lambda at pow_;norm_num at pow_;linarith only [pow_,us]
  have tl:(3660/10000:ℝ) ≤ tSlope:=by unfold tSlope;linarith only [ls]
  have th:tSlope ≤ 3661/10000:=by unfold tSlope;linarith only [us]
  have dl:=pow_le_pow_left₀ (show (0:ℝ) ≤ 124544/100000 by norm_num) low 2
  have dh:=pow_le_pow_left₀ ap.le high 2
  have sq:0 < sharpRate^2:=pow_pos ap 2
  refine ⟨low,high,tl,th,?_,?_,?_,?_⟩
  · unfold uSlope;apply (le_div_iff₀ sq).mpr;norm_num at dh;linarith only [dh,tl]
  · unfold uSlope;apply (div_le_iff₀ sq).mpr;norm_num at dl;linarith only [dl,th]
  · unfold vSlope;apply (le_div_iff₀ sq).mpr;norm_num at dh;linarith only [dh]
  · unfold vSlope;apply (div_le_iff₀ sq).mpr;norm_num at dl;linarith only [dl]

#print axioms root_six
#print axioms exact_slopes
#print axioms parameter_intervals
end MinkowskiSeparation.RunGrowth.Continuant

