import ExactContinuantParameters
namespace MinkowskiSeparation.RunGrowth.Continuant
noncomputable def exactForm (Q P:ℝ):ℝ:=min (Q+tSlope*P) (uSlope*Q+vSlope*P)
private noncomputable def upperForm (Q P:ℝ):ℝ:=min (Q+(3661/10000:ℝ)*P) ((8808/10000:ℝ)*Q+(6449/10000:ℝ)*P)

private theorem majorize {Q P:ℝ} (pp:0 ≤ P) (ord:P ≤ Q):exactForm Q P ≤ upperForm Q P:=by
  obtain ⟨_,_,_,th,_,uh,_,vh⟩:=parameter_intervals
  have qp:=pp.trans ord
  unfold exactForm upperForm
  gcongr

private theorem positiveForm {Q P:ℝ} (pp:0 ≤ P) (ord:P ≤ Q):0 ≤ exactForm Q P:=by
  obtain ⟨_,_,tl,_,ul,_,vl,_⟩:=parameter_intervals
  have qp:=pp.trans ord
  unfold exactForm
  have a:0≤tSlope:=by linarith only [tl]
  have b:0≤uSlope:=by linarith only [ul]
  have c:0≤vSlope:=by linarith only [vl]
  exact le_min (by positivity) (by positivity)

private theorem cone_bounds {Q P:ℝ} (pp:0 ≤ P) (ord:P ≤ Q):
    (1552/1000:ℝ)*upperForm Q P ≤ (8805/10000:ℝ)*(Q+P)+(6445/10000:ℝ)*Q ∧
    (2407/1000:ℝ)*upperForm Q P ≤ 2*Q+P+(3660/10000:ℝ)*Q ∧
    (2998/1000:ℝ)*upperForm Q P ≤ 3*Q+P+(3660/10000:ℝ)*Q ∧
    (2998/1000:ℝ)*upperForm Q P ≤ (8805/10000:ℝ)*(3*Q+P)+(6445/10000:ℝ)*Q:=by
  unfold upperForm
  rw [min_def]
  split <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith

private theorem compare_rate {Q P c:ℝ} (pp:0 ≤ P) (ord:P ≤ Q) {k:ℕ} (h:sharpRate^k ≤ c):
    sharpRate^k*exactForm Q P ≤ c*upperForm Q P:=by
  have rp:0 ≤ sharpRate:=le_trans (by norm_num : (0:ℝ)≤124544/100000) parameter_intervals.1
  exact mul_le_mul h (majorize pp ord) (positiveForm pp ord) ((pow_nonneg rp _).trans h)

theorem exact_one_run {Q P:ℝ} (pp:0 ≤ P) (ord:P ≤ Q) {r:ℕ} (rpos:0<r):
    sharpRate^weight r*exactForm Q P ≤ exactForm ((r:ℝ)*Q+P) Q:=by
  obtain ⟨lo,hi,tl,th,ul,uh,vl,vh⟩:=parameter_intervals
  obtain ⟨u2,v2,u4,v4⟩:=exact_slopes
  obtain ⟨c1,c2,c3,c4⟩:=cone_bounds pp ord
  have qp:=pp.trans ord
  have pos:0 ≤ sharpRate:=by linarith only [lo]
  have two:sharpRate^2 ≤ 1552/1000:=(pow_le_pow_left₀ pos hi 2).trans (by norm_num)
  have four:sharpRate^4 ≤ 2407/1000:=(pow_le_pow_left₀ pos hi 4).trans (by norm_num)
  have five:sharpRate^5 ≤ 2998/1000:=(pow_le_pow_left₀ pos hi 5).trans (by norm_num)
  have l:exactForm Q P ≤ Q+tSlope*P:=min_le_left _ _
  have h:exactForm Q P ≤ uSlope*Q+vSlope*P:=min_le_right _ _
  by_cases a:r=1
  · subst r;simp only [weight,if_true,Nat.cast_one,one_mul,exactForm]
    apply le_min
    · apply (mul_le_mul_of_nonneg_left h (pow_nonneg pos 2)).trans_eq
      linear_combination Q*u2+P*v2
    · apply ((compare_rate pp ord two).trans c1).trans
      gcongr
  · by_cases b:r=2
    · subst r;simp only [weight,if_neg a,if_true,Nat.cast_ofNat,exactForm]
      apply le_min
      · apply ((compare_rate pp ord four).trans c2).trans
        gcongr
      · apply (mul_le_mul_of_nonneg_left l (pow_nonneg pos 4)).trans_eq
        linear_combination -Q*u4-P*v4
    · have long:(3:ℝ)≤r:=by exact_mod_cast (by omega : 3≤r)
      have u0:0≤uSlope:=by linarith only [ul]
      have hq:3*Q+P≤(r:ℝ)*Q+P:=by gcongr
      simp only [weight,if_neg a,if_neg b,exactForm]
      apply le_min
      · apply ((compare_rate pp ord five).trans c3).trans
        gcongr
      · apply ((compare_rate pp ord five).trans c4).trans
        gcongr

theorem exact_accumulated (rs:List ℕ) (pos:∀ r∈rs,0<r):
    sharpRate^score rs*exactForm 1 1 ≤ exactForm (den rs).1 (den rs).2:=by
  induction rs with
  | nil=>simp [score,den]
  | cons r rs ih=>
    have tail:∀ t∈rs,0<t:=fun t ht=>pos t (List.mem_cons_of_mem _ ht)
    have ord:((den rs).2:ℝ)≤(den rs).1:=by exact_mod_cast order rs tail
    have gain:=exact_one_run (by positivity) ord (pos r List.mem_cons_self)
    have sp:0 ≤ sharpRate:=le_trans (by norm_num : (0:ℝ)≤124544/100000) parameter_intervals.1
    simpa only [score,List.map_cons,List.sum_cons,pow_add,mul_assoc,den,Nat.cast_mul,Nat.cast_add] using
      (mul_le_mul_of_nonneg_left (ih tail) (pow_nonneg sp (weight r))).trans gain

#print axioms exact_one_run
#print axioms exact_accumulated
end MinkowskiSeparation.RunGrowth.Continuant

