import ExcursionRecursion
open private MinkowskiSeparation.Bisection.Excursion.split_net MinkowskiSeparation.Bisection.Excursion.lower_unit MinkowskiSeparation.Bisection.Excursion.upper_unit from ExcursionRecursion
namespace MinkowskiSeparation.Bisection.Excursion
open Set OMA.S_oeis_a048820

private theorem sq_le_pow (k:ℕ) (h:4 ≤ k): k^2 ≤ 2^k:=by
  induction k,h using Nat.le_induction with
  | base=>decide
  | succ k hk ih=>
    rw [pow_succ (2:ℕ) k];have a:2*k+1 ≤ k^2:=by nlinarith only [Nat.mul_le_mul hk (show 1 ≤ k by omega),Nat.mul_le_mul_left k hk,hk]
    nlinarith only [ih,a]

theorem critical_positive {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {q e M:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):0 < critical f q e M:=by
  have chain (k:ℕ):critical f q (e+(k:ℝ)*q) ((2:ℝ)^k*M) ≤ critical f q e M:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      have pp:0 < e+(k:ℝ)*q:=by positivity
      have old:=critical_recursion hf qp pp (mul_pos (by positivity : 0 < (2:ℝ)^k) Mp)
      have step:critical f q (q+(e+(k:ℝ)*q)) (2*((2:ℝ)^k*M)) ≤ critical f q (e+(k:ℝ)*q) ((2:ℝ)^k*M):=by
        rw [old];exact le_max_left _ _
      push_cast
      rw [show e+((k:ℝ)+1)*q=q+(e+(k:ℝ)*q) by ring,pow_succ,show (2:ℝ)^k*2*M=2*(2^k*M) by ring]
      exact step.trans ih
  obtain ⟨k,large⟩:=exists_nat_gt (q*(q+e)/M+4)
  have pos:0 < q*(q+e)/M:=by positivity
  have four:4 ≤ k:=by exact_mod_cast (by linarith only [pos,large]: (4:ℝ) ≤ (k:ℝ))
  have kp:0 < (k:ℝ):=by exact_mod_cast (show 0 < k by omega)
  have sq:(k:ℝ)^2 ≤ (2:ℝ)^k:=by exact_mod_cast sq_le_pow k four
  have big:q*(q+e)<k*M:=(div_lt_iff₀ Mp).mp (by linarith)
  have one:1 ≤ (k:ℝ):=by exact_mod_cast (show 1 ≤ k by omega)
  have largem:q*(e+(k:ℝ)*q)<(2:ℝ)^k*M:=by
    nlinarith only [mul_lt_mul_of_pos_left big kp,mul_le_mul_of_nonneg_right sq Mp.le,
      mul_nonneg (sub_nonneg.mpr one) (mul_pos qp ep).le]
  have val:=le_critical (M:=(2:ℝ)^k*M) hf qp (show 0 < e+(k:ℝ)*q by positivity)
    (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  have simpval:net f q (e+(k:ℝ)*q) ((2:ℝ)^k*M) 1=1/(q*(e+(k:ℝ)*q))-1/((2:ℝ)^k*M):=by simp [net,span,blend,hf.2.2.1]
  rw [simpval] at val
  exact (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) largem)).trans_le (val.trans (chain k))

/-- Each rational below the right endpoint has a strictly better point in its chart. -/
theorem rational_submax {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (a b:ℕ) (small:a < b) {q e M:ℝ}
    (qp:0 < q) (ep:0 < e) (Mp:0 < M):
    net f q e M ((a:ℝ)/b)<critical f q e M:=by
  induction b using Nat.strong_induction_on generalizing a q e M with
  | h b recur=>
    by_cases za:a=0
    · subst a;simpa [net,span,hf.2.1] using critical_positive hf qp ep Mp
    have ap:0 < (a:ℝ):=by exact_mod_cast (show 0 < a by omega)
    have bp:0 < (b:ℝ):=by exact_mod_cast (show 0 < b by omega)
    have ab:(a:ℝ)<(b:ℝ):=by exact_mod_cast small
    rw [critical_recursion hf qp ep Mp]
    by_cases left:2*a<b
    · let v:ℝ:=(a:ℝ)/((b-a:ℕ):ℝ)
      have vp:0 < (b:ℝ)-a:=sub_pos.mpr ab
      have vt:v=(a:ℝ)/((b:ℝ)-a):=by simp [v,Nat.cast_sub small.le]
      have va:(a:ℝ)<(b:ℝ)-a:=by
        have twice:(2:ℝ)*a<b:=by exact_mod_cast left
        linarith
      have hv:v∈Icc (0:ℝ) 1:=by rw [vt];exact ⟨div_nonneg ap.le vp.le,(div_le_one vp).mpr va.le⟩
      have eq:lowerMap v=(a:ℝ)/b:=by
        rw [vt,lowerMap,show 1+(a:ℝ)/((b:ℝ)-a)=(b:ℝ)/((b:ℝ)-a) by field_simp;ring];field_simp
      rw [←eq,(MinkowskiSeparation.Bisection.Excursion.split_net hf qp ep Mp hv).1]
      exact lt_of_lt_of_le (recur (b-a) (by omega) a (by omega) qp (add_pos qp ep) (by positivity)) (le_max_left _ _)
    · let v:ℝ:=((2*a-b:ℕ):ℝ)/a
      have vt:v=(2*(a:ℝ)-b)/a:=by simp [v,Nat.cast_sub (by omega : b ≤ 2*a)]
      have dbl:(b:ℝ) ≤ 2*(a:ℝ):=by exact_mod_cast (show b ≤ 2*a by omega)
      have hv:v∈Icc (0:ℝ) 1:=by rw [vt];exact ⟨div_nonneg (sub_nonneg.mpr dbl) ap.le,(div_le_one ap).mpr (by linarith)⟩
      have eq:upperMap v=(a:ℝ)/b:=by
        rw [vt,upperMap,show 2-(2*(a:ℝ)-b)/a=(b:ℝ)/a by field_simp;ring];field_simp
      rw [←eq,(MinkowskiSeparation.Bisection.Excursion.split_net hf qp ep Mp hv).2]
      apply lt_of_lt_of_le _ (le_max_right _ _)
      exact add_lt_add_right (recur a small (2*a-b) (by omega) (add_pos qp ep) ep (by positivity)) _

#print axioms critical_positive
#print axioms rational_submax
end MinkowskiSeparation.Bisection.Excursion
