import ExceptionalIntegerCriterion
open private MinkowskiSeparation.MixedGrowth.integer_gap from ExceptionalIntegerCriterion
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology

def orbitCode (p q n:ℕ):ℕ×ℕ:=(Orbit.nextDyad^[n]) (Orbit.question p q)
def orbitRational (p q n:ℕ):ℚ:=let v:=orbitCode p q n;(v.1:ℚ)/2^v.2

theorem rational_iterate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (qp:0 < q) (le:p ≤ q) (n:ℕ):((orbitRational p q n:ℚ):ℝ)=(f^[n+1]) ((p:ℝ)/q):=by
  have bounds (k:ℕ):(orbitCode p q k).1 ≤ 2^(orbitCode p q k).2:=by
    cases k with
    | zero=>exact Orbit.bounded_code p q
    | succ n=>simpa only [orbitCode,Function.iterate_succ_apply',Orbit.nextDyad] using
        (Orbit.bounded_code (orbitCode p q n).1 (2^(orbitCode p q n).2))
  have cast_ (k:ℕ):((orbitRational p q k:ℚ):ℝ)=Orbit.dyad (orbitCode p q k):=by
    simp [orbitRational,Orbit.dyad]
  rw [cast_]
  induction n with
  | zero=>exact (Orbit.question_eq hf p q qp le).symm
  | succ n ih=>
    rw [Function.iterate_succ_apply',←ih,Orbit.next_eq hf _ (bounds n)]
    simp only [orbitCode,Function.iterate_succ_apply']

private theorem witness_data {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (w:integerWitness p q):
    (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧ SmallStep f 0 ((p:ℝ)/q):=by
  obtain ⟨hp,pq,c,l,r,test⟩:=w
  have Q:0 < (q:ℝ):=by exact_mod_cast hp.trans pq
  refine ⟨⟨(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) Q).mpr ?_,(div_lt_div_iff₀ Q (by norm_num : (0:ℝ)<7)).mpr ?_⟩,
    ⟨p,q,hp,pq,c,rfl,(MinkowskiSeparation.MixedGrowth.integer_gap hf hp pq).mp test⟩⟩
  · rw [mul_comm (p:ℝ) 12];exact_mod_cast l
  · rw [mul_comm (p:ℝ) 7];exact_mod_cast r

theorem fixed_tube_rate {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r x y:ℝ}
    (ux:x∈Icc (0:ℝ) 1) (uy:y∈Icc (0:ℝ) 1) (z:SharedTube 0 r x y) (n:ℕ):
    |(f^[n]) x-(f^[n]) y| ≤ 1/(2:ℝ)^n:=by
  have I (u:ℝ) (in_:u∈Icc (0:ℝ) 1) (k:ℕ):(f^[k]) u∈Icc (0:ℝ) 1:=by
    induction k with
    | zero=>exact in_
    | succ k ih=>
      rw [Function.iterate_succ_apply']
      have mono:=Orbit.increasing hf
      exact ⟨hf.2.1 ▸ mono (by norm_num : (0:ℝ)∈Icc 0 1) ih ih.1,hf.2.2.1 ▸ mono ih (by norm_num : (1:ℝ)∈Icc 0 1) ih.2⟩
  apply tube_distance (r:=(f^[n]) r)
  induction n with
  | zero=>exact z
  | succ n ih=>simpa only [Function.iterate_succ_apply'] using tube_next hf (I x ux n) (I y uy n) ih

private theorem equal_of_dyadic_error {x y:ℝ} (rate:∀ n:ℕ,|x-y| ≤ 2/(2:ℝ)^n):x=y:=by
  by_contra ne
  have dp:0 < |x-y|:=abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,big⟩:=pow_unbounded_of_one_lt (2/|x-y|) (by norm_num : (1:ℝ)<2)
  have num:2 < 2^n*|x-y|:=(div_lt_iff₀ dp).mp big
  have lim:|x-y| *2^n ≤ 2:=(le_div_iff₀ (by positivity)).mp (rate n)
  linarith only [num,lim,mul_comm ((2:ℝ)^n) |x-y|]

theorem only_fixed_in_tube {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {r x y:ℝ}
    (ux:x∈Icc (0:ℝ) 1) (uy:y∈Icc (0:ℝ) 1) (fx:f x=x) (fy:f y=y) (in_:SharedTube 0 r x y):x=y:=by
  apply equal_of_dyadic_error
  intro n
  have near:=fixed_tube_rate hf ux uy in_ n
  rw [Function.iterate_fixed fx n,Function.iterate_fixed fy n] at near
  exact near.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def Names (p q:ℕ) (x:ℝ):Prop:=∀ n:ℕ,|x-((orbitRational p q n:ℚ):ℝ)| ≤ 1/(2:ℝ)^n

theorem name_unique {p q:ℕ} {x y:ℝ} (nx:Names p q x) (ny:Names p q y):x=y:=by
  apply equal_of_dyadic_error
  intro n
  have tri:=abs_sub_le x ((orbitRational p q n:ℚ):ℝ) y
  rw [abs_sub_comm ((orbitRational p q n:ℚ):ℝ) y] at tri
  have scale:2/(2:ℝ)^n=2*(1/2^n):=by ring
  rw [scale];linarith only [tri,nx n,ny n]

theorem name_of_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (w:integerWitness p q):
    ∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x ∧ Names p q x:=by
  obtain ⟨win,start⟩:=witness_data hf w
  obtain ⟨x,half,fx,li,_,rate⟩:=exceptional_limit hf win start
  refine ⟨x,half,fx,li,?_⟩
  let r:ℝ:=(p:ℝ)/q
  have state (n:ℕ):SmallStep f n ((f^[n]) r):=by
    induction n with
    | zero=>exact start
    | succ n ih=>rw [Function.iterate_succ_apply'];exact (amplify_step hf ih).1
  intro n
  rw [rational_iterate hf (w.1.trans w.2.1) w.2.1.le]
  obtain ⟨a,b,ap,ab,_,_,gap⟩:=state (n+1)
  have Q:(2:ℝ) ≤ b:=by exact_mod_cast (show 2 ≤ b by omega)
  have po:(2:ℝ)^n ≤ (b:ℝ)^(n+1+3):=(pow_le_pow_left₀ (by norm_num) Q n).trans
    (pow_le_pow_right₀ (by linarith) (by omega))
  have P:0 < (2:ℝ)^n:=by positivity
  have B:0 < (b:ℝ):=by linarith
  have bound:=rate (n+1)
  have z:2*(1/(8*(b:ℝ)^(n+1+3))) ≤ 1/(2:ℝ)^n:=by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) P]
    nlinarith only [po,pow_pos B (n+1+3)]
  exact bound.trans ((mul_le_mul_of_nonneg_left gap.le (by norm_num : (0:ℝ)≤2)).trans z)

theorem exceptional_names {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}:
    (x∈Ioo (0:ℝ) (1/2) ∧ f x=x ∧ Liouville x) ↔ ∃ p q:ℕ,integerWitness p q ∧ Names p q x:=by
  constructor
  · rintro ⟨half,fx,li⟩
    obtain ⟨p,q,pp,pq,cop,win,sm,err⟩:=nearby_code_of_liouville hf half fx li
    have Q:0 < (q:ℝ):=by exact_mod_cast pp.trans pq
    have low:5*q < 12*p:=by
      have b:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) Q).mp win.1
      rw [mul_comm (p:ℝ) 12] at b;exact_mod_cast b
    have up:7*p < 3*q:=by
      have b:=(div_lt_div_iff₀ Q (by norm_num : (0:ℝ)<7)).mp win.2
      rw [mul_comm (p:ℝ) 7] at b;exact_mod_cast b
    refine ⟨p,q,⟨pp,pq,cop,low,up,(MinkowskiSeparation.MixedGrowth.integer_gap hf pp pq).mpr sm⟩,?_⟩
    let r:ℝ:=(p:ℝ)/q
    have ux:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
    have ur:r∈Icc (0:ℝ) 1:=⟨by linarith [win.1],by linarith [win.2]⟩
    have tube:SharedTube 0 r x r:=⟨p,q,pp,pq,cop,rfl,err.trans_le (one_div_le_one_div_of_le (by positivity) (by change 8*(q:ℝ)^3 ≤ 32*q^3;nlinarith only [pow_pos Q 3])),by dsimp [r];rw [sub_self,abs_zero];positivity⟩
    intro n
    have near:=fixed_tube_rate hf ux ur tube (n+1)
    rw [Function.iterate_fixed fx] at near
    rw [rational_iterate hf (pp.trans pq) pq.le]
    exact near.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · rintro ⟨p,q,w,nx⟩
    obtain ⟨y,hy,fy,li,ny⟩:=name_of_witness hf w
    rw [name_unique nx ny];exact ⟨hy,fy,li⟩

#print axioms only_fixed_in_tube
#print axioms exceptional_names
end MinkowskiSeparation.MixedGrowth

