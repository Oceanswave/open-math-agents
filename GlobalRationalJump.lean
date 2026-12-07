import RationalJumpBound
import RationalSeparation8192
import SeparationWindows8192
namespace MinkowskiSeparation.Jump
open OMA.S_oeis_a048820

private theorem narrow_window {M J x y:ℝ} {q:ℕ} (mr:0<M) (qbig:1024≤q)
    (ll:110197*M<262144*J) (rr:262144*(J+2)<110199*M)
    (low:J≤M*y) (high:M*y≤J+2) (near:|y-x|≤1/(2*(q:ℝ)^2)) : Strong.region x := by
  have yl : 110197<262144*y:=lt_of_mul_lt_mul_right
    (by nlinarith only [ll,low] : 110197*M<(262144*y)*M) mr.le
  have yr : 262144*y<110199:=lt_of_mul_lt_mul_right
    (by nlinarith only [rr,high] : (262144*y)*M<110199*M) mr.le
  have qr : (1024:ℝ)≤q:=by exact_mod_cast qbig
  have error : 1/(2*(q:ℝ)^2)≤1/(2*(1024:ℝ)^2):=by gcongr
  obtain ⟨neg,pos⟩:=abs_le.mp near
  constructor <;> linarith only [yl,yr,error,neg,pos]

private theorem from_lower_window {x y:ℝ} {q:ℕ} (qbig:1024≤q)
    (low:(first8192:ℝ)≤(2^8192:ℕ)*y) (high:(2^8192:ℕ)*y≤(first8192:ℝ)+2)
    (near:|y-x|≤1/(2*(q:ℝ)^2)) : Strong.region x := by
  let M:ℕ:=2^8192
  have cap : 110197*M<262144*first8192 ∧ 262144*(first8192+2)<110199*M:=by decide +kernel
  have mr : 0<(M:ℝ):=by exact_mod_cast (show 0<M by dsimp [M];positivity)
  have ll : (110197:ℝ)*M<262144*first8192:=by exact_mod_cast cap.1
  have rr : 262144*((first8192:ℝ)+2)<110199*M:=by exact_mod_cast cap.2
  change (first8192:ℝ)≤(M:ℝ)*y at low
  change (M:ℝ)*y≤(first8192:ℝ)+2 at high
  exact narrow_window mr qbig ll rr low high near

theorem oriented_failure {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (hp:0<p) (pq:p<q)
    (cop:p.Coprime q) (large:19<q) (bad:|f ((p:ℝ)/q)-(p:ℝ)/q|≤1/(2*(q:ℝ)^2)) :
    ∃ r:ℕ,(r=p ∨ r=q-p) ∧ 0<r ∧ r<q ∧ Strong.region ((r:ℝ)/q) ∧ |f ((r:ℝ)/q)-(r:ℝ)/q|≤1/(q:ℝ)^2 := by
  have big : 2^8192<q:=by
    by_contra! small
    exact (not_lt_of_ge bad) (reduced8192 hf hp pq cop large small)
  have lower : 1024≤q:=(show 1024≤2^8192 by decide +kernel).trans big.le
  have qr : 0<(q:ℝ):=by exact_mod_cast hp.trans pq
  have half : 1/(2*(q:ℝ)^2)≤1/(q:ℝ)^2:=by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (q:ℝ)]
  obtain lhs|rhs:=outside_exceptional_windows8192 hf hp pq cop large bad
  · exact ⟨p,Or.inl rfl,hp,pq,from_lower_window lower lhs.1 lhs.2 bad,bad.trans half⟩
  · let r:=q-p
    have rr : (r:ℝ)/q=1-(p:ℝ)/q:=by
      dsimp [r]
      rw [Nat.cast_sub pq.le];field_simp
    have mem : (p:ℝ)/q∈Set.Icc (0:ℝ) 1:=⟨by positivity,(div_le_one qr).mpr (by exact_mod_cast pq.le)⟩
    have symm:=hf.2.2.2.1 _ mem
    have eq : f ((r:ℝ)/q)-(r:ℝ)/q= - (f ((p:ℝ)/q)-(p:ℝ)/q):=by rw [rr,symm];ring
    have bad' : |f ((r:ℝ)/q)-(r:ℝ)/q|≤1/(2*(q:ℝ)^2):=by rwa [eq,abs_neg]
    refine ⟨r,Or.inr rfl,by dsimp [r];omega,by dsimp [r];omega,?_,bad'.trans half⟩
    apply from_lower_window lower _ _ bad'
    · rw [rr,symm];nlinarith only [rhs.2]
    · rw [rr,symm];nlinarith only [rhs.1]

theorem global_separation {s:Box} (cert:Certified s) {Q:ℕ} (cut:Q<s.b+s.d)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ} (hp:0<p) (pq:p<q) (cop:p.Coprime q) (large:19<q) (budget:q≤Q) :
    1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  by_contra! bad
  obtain ⟨r,_,hr,rq,reg,close⟩:=oriented_failure hf hp pq cop large bad
  have h:=(cert.2 hf hr rq reg close).den
  omega
#print axioms global_separation
end MinkowskiSeparation.Jump

