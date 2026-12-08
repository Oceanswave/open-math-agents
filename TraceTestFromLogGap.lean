import IntegerSwapMargins
import TraceRunDrift
namespace MinkowskiSeparation.Swaps.Distortion
noncomputable section

theorem traceTest_from_margin {A t L:ℕ} (ap:0<A) (large:4≤L) {E:ℝ} (ep:1<E)
    (eig:E^2+1=(t:ℝ)*E) (up:Bool)
    (margin:let f:ℝ:=(1+1/(A:ℝ))^4
            if up then f*2^L<E^2 else f*E^2<2^L):
    traceTest A t L up=true:=by
  have pos:0<(A:ℝ):=by exact_mod_cast ap
  have add:0<(A:ℝ)+1:=by positivity
  have ratio:(1+1/(A:ℝ))^4=((A:ℝ)+1)^4/(A:ℝ)^4:=by rw [←div_pow];congr 1;field_simp
  have a0:0<A^4:=pow_pos ap _
  cases up
  · have step:A+1≤2*A:=by omega
    have b:=Nat.pow_le_pow_left step 4
    rw [mul_pow] at b
    have four:2^4≤2^L:=Nat.pow_le_pow_right (by decide) large
    have fit:(A+1)^4≤2^L*A^4:=b.trans (Nat.mul_le_mul_right _ four)
    simp only [traceTest,Bool.false_eq_true,if_false,decide_eq_true_eq]
    refine ⟨fit,(rational_trace_test (by positivity) fit ep eig).2.mpr ?_⟩
    simp only [Bool.false_eq_true,if_false,ratio,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos pos 4)] at margin
    push_cast
    apply (lt_div_iff₀ (pow_pos add 4)).mpr
    linarith only [margin]
  · have fit:A^4≤2^L*(A+1)^4:=(Nat.pow_le_pow_left (by omega : A≤A+1) 4).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    simp only [traceTest,if_true,decide_eq_true_eq]
    refine ⟨fit,(rational_trace_test (by positivity) fit ep eig).1.mpr ?_⟩
    simp only [if_true,ratio] at margin
    push_cast
    convert margin using 1 <;> ring

theorem traceTest_from_log_gap {A t L:ℕ} (ap:0<A) (large:4≤L) {E:ℝ} (ep:1<E)
    (eig:E^2+1=(t:ℝ)*E) (up:Bool)
    (gap:let r:=Real.log (E^2/(2:ℝ)^L)/2
         if up then 2/(A:ℝ)<r else 2/(A:ℝ)< -r):
    traceTest A t L up=true:=by
  let U:ℝ:=2^L
  let F:ℝ:=(1+1/(A:ℝ))^4
  have pos:0<(A:ℝ):=by exact_mod_cast ap
  have ep':0<E:=by linarith
  have upos:0<U:=by positivity
  have fp:0<1+1/(A:ℝ):=by positivity
  have logF:Real.log F≤4/(A:ℝ):=by
    dsimp [F];rw [Real.log_pow]
    have h:=Real.log_le_sub_one_of_pos fp
    norm_num only [Nat.cast_ofNat]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have lf:0<F:=pow_pos fp _
  apply traceTest_from_margin ap large ep eig up
  change (if up then F*U<E^2 else F*E^2<U)
  change (if up then 2/(A:ℝ)<Real.log (E^2/U)/2 else 2/(A:ℝ)< -(Real.log (E^2/U)/2)) at gap
  rw [Real.log_div (pow_ne_zero 2 ep'.ne') upos.ne'] at gap
  rw [div_eq_mul_inv (2:ℝ) (A:ℝ)] at gap
  rw [div_eq_mul_inv (4:ℝ) (A:ℝ)] at logF
  cases up
  · simp only [Bool.false_eq_true,if_false] at gap ⊢
    apply (Real.log_lt_log_iff (mul_pos lf (pow_pos ep' 2)) upos).mp
    rw [Real.log_mul lf.ne' (pow_ne_zero 2 ep'.ne')];linarith only [gap,logF]
  · simp only [if_true] at gap ⊢
    apply (Real.log_lt_log_iff (mul_pos lf upos) (pow_pos ep' 2)).mp
    rw [Real.log_mul lf.ne' upos.ne'];linarith only [gap,logF]

#print axioms traceTest_from_log_gap
end
end MinkowskiSeparation.Swaps.Distortion

