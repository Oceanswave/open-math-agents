import ExceptionalFixedDerivative
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

def integerWitness (p q:ℕ):Prop:=
  0<p ∧ p<q ∧ p.Coprime q ∧ 5*q<12*p ∧ 7*p<3*q ∧
    let v:=Orbit.question p q
    8*(q:ℤ)^2*|(q:ℤ)*v.1-(2:ℤ)^v.2*p| < (2:ℤ)^v.2

private theorem integer_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (pp:0<p) (pq:p<q):(let v:=Orbit.question p q
    8*(q:ℤ)^2*|(q:ℤ)*v.1-(2:ℤ)^v.2*p| < (2:ℤ)^v.2) ↔
    |f ((p:ℝ)/q)-(p:ℝ)/q|<1/(8*(q:ℝ)^3):=by
  let v:=Orbit.question p q
  let M:ℝ:=(2:ℝ)^v.2
  let z:ℤ:=(q:ℤ)*v.1-(2:ℤ)^v.2*p
  have qp:0<q:=pp.trans pq
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have Mp:0<M:=by dsimp [M];positivity
  have val:f ((p:ℝ)/q)=(v.1:ℝ)/M:=Orbit.question_eq hf p q qp pq.le
  have eq:(M*q)*|f ((p:ℝ)/q)-(p:ℝ)/q|=|(z:ℝ)|:=by
    rw [val,←abs_of_pos (mul_pos Mp qr),←abs_mul]
    congr 1
    dsimp only [z];push_cast
    change M*q*((v.1:ℝ)/M-(p:ℝ)/q)=(q:ℝ)*v.1-M*p
    field_simp <;> ring
  have absCast:((|z|:ℤ):ℝ)=|(z:ℝ)|:=by norm_cast
  have cast_:(8*(q:ℤ)^2*|z| < (2:ℤ)^v.2) ↔ (8*(q:ℝ)^2*|(z:ℝ)| < M):=by
    rw [←absCast];unfold M;exact_mod_cast Iff.rfl
  change (8*(q:ℤ)^2*|z| < (2:ℤ)^v.2) ↔ _
  rw [cast_,←eq,lt_div_iff₀ (by positivity)]
  have assoc:8*(q:ℝ)^2*(M*q*|f ((p:ℝ)/q)-(p:ℝ)/q|)=M*(|f ((p:ℝ)/q)-(p:ℝ)/q| *(8*q^3)):=by ring
  rw [assoc]
  conv_lhs => rhs; rw [←mul_one M]
  exact mul_lt_mul_iff_right₀ Mp

theorem integer_witness_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    (∃ x∈Ioo (0:ℝ) (1/2),f x=x ∧ Liouville x) ↔ ∃ p q:ℕ,integerWitness p q:=by
  rw [exceptional_iff_rational hf]
  have ranges (p q:ℕ) (qp:0<q):(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ↔ 5*q<12*p ∧ 7*p<3*q:=by
    have qr:0<(q:ℝ):=by exact_mod_cast qp
    change 5/12<(p:ℝ)/q ∧ (p:ℝ)/q<3/7 ↔ _
    rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) qr,div_lt_div_iff₀ qr (by norm_num : (0:ℝ)<7)]
    rw [mul_comm (p:ℝ) 12,mul_comm (p:ℝ) 7]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨r,win,p,q,pp,pq,cop,rep,small⟩
    rw [rep] at win small
    obtain ⟨lo,hi⟩:=(ranges p q (pp.trans pq)).mp win
    exact ⟨p,q,pp,pq,cop,lo,hi,(integer_gap hf pp pq).mpr small⟩
  · rintro ⟨p,q,pp,pq,cop,lo,hi,small⟩
    exact ⟨_,(ranges p q (pp.trans pq)).mpr ⟨lo,hi⟩,p,q,pp,pq,cop,rfl,(integer_gap hf pp pq).mp small⟩

theorem exceptional_countable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    {x:ℝ | x∈Ioo (0:ℝ) (1/2) ∧ f x=x ∧ Liouville x}.Countable:=by
  let S:={x:ℝ | x∈Ioo (0:ℝ) (1/2) ∧ f x=x ∧ Liouville x}
  apply (HereditarilyLindelofSpace.isLindelof S).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x h
  obtain ⟨half,fx,li⟩:=h
  obtain ⟨d,dp,iso⟩:=isolated_exceptional hf half fx li
  refine ⟨Metric.ball x d,Metric.isOpen_ball,?_⟩
  ext y
  constructor
  · rintro ⟨mem,half_,fy,_⟩
    exact iso y (by simpa only [Metric.mem_ball,Real.dist_eq] using mem) fy
  · rintro rfl
    exact ⟨Metric.mem_ball_self dp,half,fx,li⟩

#print axioms integer_witness_iff
#print axioms exceptional_countable
end MinkowskiSeparation.MixedGrowth

