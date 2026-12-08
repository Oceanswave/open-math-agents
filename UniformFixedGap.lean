import AttractingLiouville
open private MinkowskiSeparation.Bisection.seed_open from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem liouville_of_one_approximation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Icc (0:ℝ) 1) (fx:f x=x) (irr:Irrational x) {p q:ℕ} (pp:0 < p) (pq:p < q) (cop:p.Coprime q)
    (err:|x-(p:ℝ)/q|<1/(8*(q:ℝ)^3)):Liouville x:=by
  have all (h:ℕ):∃ P Q:ℕ,0 < P ∧ P < Q ∧ P.Coprime Q ∧ |x-(P:ℝ)/Q|<1/(8*(Q:ℝ)^(h+3)):=by
    induction h with
    | zero=>exact ⟨p,q,pp,pq,cop,err⟩
    | succ h ih=>
      obtain ⟨P,Q,hp,hq,c,eb⟩:=ih
      obtain ⟨i,N,ip,im,odd,_,val,_,chart⟩:=image_chart hf hp hq c rfl h
      have improved:=(chart x unit eb).1
      rw [fx,val] at improved
      exact ⟨i,2^N,ip,im,odd,by simpa using improved⟩
  intro n
  obtain ⟨P,Q,hp,hq,_,close⟩:=all n
  have Qp:0 < (Q:ℝ):=by exact_mod_cast hp.trans hq
  have one:1≤(Q:ℝ):=by exact_mod_cast hp.trans hq
  have pow:(Q:ℝ)^n≤(Q:ℝ)^(n+3):=pow_le_pow_right₀ one (by omega)
  refine ⟨P,Q,by exact_mod_cast (show 1 < Q by omega),?_,?_⟩
  · push_cast;intro eq;exact irr ⟨(P:ℚ)/Q,by push_cast;exact eq.symm⟩
  · push_cast;apply close.trans_le (one_div_le_one_div_of_le (pow_pos Qp n) ?_)
    nlinarith only [pow,pow_nonneg Qp.le (n+3)]

theorem uniform_cubic_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (p q:ℕ) (qp:0 < q):
    1/(8*(q:ℝ)^3)≤|x-(p:ℝ)/q|:=by
  have w:=MinkowskiSeparation.Bisection.seed_open (lower_seed hf half fx)
  have one:1≤(q:ℝ):=by exact_mod_cast qp
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  have cap:1/(8*(q:ℝ)^3)≤1/8:=one_div_le_one_div_of_le (by norm_num) (by nlinarith only [one_le_pow₀ one (n:=3)])
  by_cases pp:0 < p
  · by_cases pq:p < q
    · let g:=Nat.gcd p q
      have gp:0 < g:=Nat.gcd_pos_of_pos_right p qp
      let P:=p/g
      let Q:=q/g
      have hp:P*g=p:=Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
      have hq:Q*g=q:=Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
      have Pp:0 < P:=Nat.pos_of_ne_zero (by intro zero;rw [zero,Nat.zero_mul] at hp;omega)
      have less:P < Q:=by
        by_contra! bad
        have no:=Nat.mul_le_mul_right g bad
        omega
      have co:P.Coprime Q:=Nat.coprime_div_gcd_div_gcd gp
      have equal:(P:ℝ)/Q=(p:ℝ)/q:=by
        apply (div_eq_div_iff (by exact_mod_cast (Pp.trans less).ne' : (Q:ℝ)≠0) qr.ne').mpr
        exact_mod_cast (show P*q=p*Q by rw [←hp,←hq];ring)
      have bounded:Q≤q:=Nat.div_le_self .. 
      by_contra! small
      apply finite
      apply liouville_of_one_approximation hf ⟨half.1.le,by linarith [half.2]⟩ fx (Orbit.left_irrational hf half fx) Pp less co
      rw [equal]
      have z:0 < (Q:ℝ):=by exact_mod_cast Pp.trans less
      apply small.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left bounded 3)
    · have ge:1≤(p:ℝ)/q:=(one_le_div qr).mpr (by exact_mod_cast le_of_not_gt pq)
      exact cap.trans (by linarith only [w.2,ge,neg_le_abs (x-(p:ℝ)/q)])
  · have zero:p=0:=by omega
    rw [zero,Nat.cast_zero,zero_div,sub_zero,abs_of_pos half.1]
    exact cap.trans (by linarith only [w.1])

theorem birth_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) {n i q:ℕ}
    (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q):
    1/((q:ℝ)^2*(2*n+5))≤|x-point n (i+1)|:=by
  let t:=2*n+4
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  by_contra! near
  have near':|x-point n (i+1)|<1/((q:ℝ)^2*(t+1)):=by
    have eq:((t:ℝ)+1)=2*n+5:=by unfold t;push_cast;ring
    rwa [eq]
  have flat:=flat_near_vertex hf fit center ld rd unit t near'
  rw [fx,(mesh_value hf (n:=n) (i:=i+1) (by omega)).2] at flat
  have gap:=uniform_cubic_gap hf half fx finite (i+1) (2^n) (Nat.two_pow_pos _)
  push_cast at gap flat
  have S:0 < (2:ℝ)^n:=by positivity
  have power:(2:ℝ)^(n+t)=16*((2:ℝ)^n)^3:=by
    rw [show n+t=n*3+4 by dsimp [t];omega,pow_add,pow_mul];ring
  rw [power] at flat
  have low:1≤|x-((i:ℝ)+1)/2^n| *(8*((2:ℝ)^n)^3):=(div_le_iff₀ (by positivity)).mp gap
  nlinarith only [flat,low]

#print axioms uniform_cubic_gap
#print axioms birth_gap
end MinkowskiSeparation.MixedGrowth

