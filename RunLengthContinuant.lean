import OptimalContinuantRate
namespace MinkowskiSeparation.RunGrowth.Continuant
noncomputable def lengthGain (r:ℕ):ℝ:=
  if r=1 then sharpRate^2 else if r=2 then sharpRate^4 else ((r:ℝ)+Real.sqrt 3)/sharpRate^2

theorem gain_pos {r:ℕ} (rp:0<r):0<lengthGain r:=by
  have sp:0<sharpRate:=lt_of_lt_of_le (by norm_num : (0:ℝ)<124544/100000) parameter_intervals.1
  unfold lengthGain
  split <;> first | split <;> positivity | positivity

private theorem active_long {Q P:ℝ} {r:ℕ} (pp:0≤P) (ord:P≤Q) (long:3≤r):
    exactForm ((r:ℝ)*Q+P) Q=uSlope*((r:ℝ)*Q+P)+vSlope*Q:=by
  obtain ⟨_,_,tl,_,_,uh,_,vh⟩:=parameter_intervals
  have dif:0≤1-uSlope:=by linarith only [uh]
  have qr:3*Q≤(r:ℝ)*Q:=mul_le_mul_of_nonneg_right (by exact_mod_cast long) (pp.trans ord)
  have const:0≤3*(1-uSlope)+tSlope-vSlope:=by linarith only [tl,uh,vh]
  unfold exactForm
  apply min_eq_right
  nlinarith only [mul_nonneg dif pp,mul_le_mul_of_nonneg_left qr dif,mul_nonneg const (pp.trans ord)]

private theorem slope_sqrt:tSlope*Real.sqrt 3=2+tSlope-Real.sqrt 3:=by
  unfold tSlope;nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

private theorem long_gain_bound {Q P:ℝ} (pp:0≤P) (ord:P≤Q) {r:ℕ} (long:3≤r):
    (((r:ℝ)+Real.sqrt 3)/sharpRate^2)*(Q+tSlope*P) ≤ exactForm ((r:ℝ)*Q+P) Q:=by
  have sp:0<sharpRate:=lt_of_lt_of_le (by norm_num : (0:ℝ)<124544/100000) parameter_intervals.1
  obtain ⟨u,v,_,_⟩:=exact_slopes
  rw [active_long pp ord long,div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos sp 2)).mpr
  have gain:0≤(r:ℝ)*tSlope+1-Real.sqrt 3:=by
    have tl:0≤tSlope:=le_trans (by norm_num : (0:ℝ)≤3660/10000) parameter_intervals.2.2.1
    have twice:2*tSlope=Real.sqrt 3-1:=by unfold tSlope;ring
    have two:(2:ℝ)≤r:=by exact_mod_cast (by omega : 2≤r)
    linarith only [mul_le_mul_of_nonneg_right two tl,twice]
  linear_combination (norm := ring_nf <;> norm_num) (-((r:ℝ)*Q+P))*u-Q*v+P*slope_sqrt+mul_nonneg gain (sub_nonneg.mpr ord)

theorem gain_step {Q P:ℝ} (pp:0≤P) (ord:P≤Q) {r:ℕ} (rp:0<r):
    lengthGain r*exactForm Q P ≤ exactForm ((r:ℝ)*Q+P) Q:=by
  by_cases a:r=1
  · simpa [lengthGain,weight,a] using exact_one_run pp ord rp
  by_cases b:r=2
  · simpa [lengthGain,weight,b] using exact_one_run pp ord rp
  have bound:=long_gain_bound pp ord (r:=r) (by omega)
  rw [lengthGain,if_neg a,if_neg b]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg (by positivity) (sq_nonneg sharpRate))).trans bound

theorem long_gain_attained {r:ℕ} (long:3≤r):
    exactForm ((r:ℝ)*1+1) 1=lengthGain r*exactForm 1 1:=by
  have sp:0<sharpRate:=lt_of_lt_of_le (by norm_num : (0:ℝ)<124544/100000) parameter_intervals.1
  obtain ⟨_,_,_,th,ul,_,vl,_⟩:=parameter_intervals
  obtain ⟨u,v,_,_⟩:=exact_slopes
  have base:exactForm 1 1=1+tSlope:=by
    unfold exactForm;simp only [mul_one];apply min_eq_left;linarith only [th,ul,vl]
  rw [active_long (by norm_num) (by norm_num) long,base,lengthGain,if_neg (by omega),if_neg (by omega),div_mul_eq_mul_div]
  apply (eq_div_iff (pow_pos sp 2).ne').mpr
  have lin:2*tSlope=Real.sqrt 3-1:=by unfold tSlope;ring
  linear_combination ((r:ℝ)+1)*u+v-slope_sqrt

theorem length_accumulated (rs:List ℕ) (pos:∀r∈rs,0<r):
    (rs.map lengthGain).prod*exactForm 1 1≤exactForm (den rs).1 (den rs).2:=by
  induction rs with
  | nil=>simp [den]
  | cons r rs ih=>
    have tail:∀k∈rs,0<k:=fun k hk=>pos _ (List.mem_cons_of_mem _ hk)
    have ord:((den rs).2:ℝ)≤(den rs).1:=by exact_mod_cast order rs tail
    have gain:=gain_step (by positivity) ord (pos _ List.mem_cons_self)
    simpa only [List.map_cons,List.prod_cons,mul_assoc,den,Nat.cast_mul,Nat.cast_add] using
      (mul_le_mul_of_nonneg_left (ih tail) (gain_pos (pos _ List.mem_cons_self)).le).trans gain

theorem length_product_bound (rs:List ℕ) (pos:∀r∈rs,0<r):
    (rs.map lengthGain).prod≤((den rs).1:ℝ):=by
  have ord:((den rs).2:ℝ)≤(den rs).1:=by exact_mod_cast order rs pos
  obtain ⟨_,_,tl,_,ul,_,vl,_⟩:=parameter_intervals
  have tp:0≤tSlope:=by linarith only [tl]
  have vp:0≤vSlope:=by linarith only [vl]
  have qp:0≤((den rs).1:ℝ):=by positivity
  have one:0<exactForm 1 1:=by unfold exactForm;apply lt_min <;> linarith only [tl,ul,vl]
  apply (mul_le_mul_iff_left₀ one).mp
  apply (length_accumulated rs pos).trans
  unfold exactForm;rw [mul_min_of_nonneg _ _ qp];apply min_le_min
  · simp only [mul_one];nlinarith only [mul_le_mul_of_nonneg_left ord tp]
  · simp only [mul_one];nlinarith only [mul_le_mul_of_nonneg_left ord vp]

#print axioms gain_step
#print axioms long_gain_attained
#print axioms length_product_bound
end MinkowskiSeparation.RunGrowth.Continuant

