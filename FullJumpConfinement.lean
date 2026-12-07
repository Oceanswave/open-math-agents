import RationalJumpInteger
open private MinkowskiSeparation.control from SeparationPruning
namespace MinkowskiSeparation.Jump
open MinkowskiConstruction MinkowskiLocalSlopes.Mesh.Orbit MinkowskiSeparation.Strong OMA.S_oeis_a048820
theorem captured_image {s:Box} (reach:Reach s) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {p q:ℕ} (h:Interior s p q) :
    (s.j:ℝ)/s.m ≤ f ((p:ℝ)/q) ∧ f ((p:ℝ)/q) ≤ ((s.j:ℝ)+1)/s.m := by
  obtain ⟨n,i,hi,eq⟩:=reach
  exact MinkowskiSeparation.control hi eq hf h

theorem confined_global {s:Box} (cert:Certified s) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {p q:ℕ} (hp:0<p) (pq:p<q) (cop:p.Coprime q) (large:19<q)
    (bad:|f ((p:ℝ)/q)-(p:ℝ)/q| ≤ 1/(2*(q:ℝ)^2)) :
    ∃ r:ℕ,(r=p ∨ r=q-p) ∧ (∃ u v:ℕ,0<u ∧ 0<v ∧ r=s.a*u+s.c*v ∧ q=s.b*u+s.d*v) ∧
    (s.j:ℝ)/s.m ≤ f ((r:ℝ)/q) ∧ f ((r:ℝ)/q) ≤ ((s.j:ℝ)+1)/s.m := by
  obtain ⟨r,sym,hr,rq,reg,near⟩:=oriented_failure hf hp pq cop large bad
  have inside:=cert.2 hf hr rq reg near
  exact ⟨r,sym,coordinates inside,captured_image cert.1 hf inside⟩

theorem confined_integer {s:Box} (cert:Certified s) {Q : ℕ→ℕ→ℕ×ℕ} (hQ:Laws Q) {p q:ℕ}
    (left:27549*q<65536*p) (right:65536*p<27550*q)
    (close : let z:=Q p q
      q*(z.1*q) < 2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2) < 2^z.2+q*(z.1*q)) :
    s.b+s.d≤q ∧ (∃ u v:ℕ,0<u ∧ 0<v ∧ p=s.a*u+s.c*v ∧ q=s.b*u+s.d*v) ∧
      let z:=Q p q
      s.j*2^z.2 ≤ s.m*z.1 ∧ s.m*z.1 ≤ (s.j+1)*2^z.2 := by
  have qp : 0<q:=by omega
  have hp : 0<p:=by omega
  have pq : p<q:=by omega
  have qr : 0<(q:ℝ):=by exact_mod_cast qp
  have l : 27549*(q:ℝ)<65536*p:=by exact_mod_cast left
  have r : 65536*(p:ℝ)<27550*q:=by exact_mod_cast right
  have cell : region ((p:ℝ)/q):=by
    constructor
    · rw [←mul_div_assoc];exact (lt_div_iff₀ qr).mpr l
    · rw [←mul_div_assoc];exact (div_lt_iff₀ qr).mpr r
  rw [unique_recursion hQ p q] at close ⊢
  have value:=question_eq exists_question p q qp pq.le
  generalize h : question p q=z at close value ⊢
  obtain ⟨v,e⟩:=z
  change minkowski ((p:ℝ)/q)=(v:ℝ)/2^e at value
  obtain ⟨ll,rr⟩:=close
  change q*(v*q) < 2^e+q*(p*2^e) at ll
  change q*(p*2^e) < 2^e+q*(v*q) at rr
  have L : (q:ℝ)*(v*q) < 2^e+q*(p*2^e):=by exact_mod_cast ll
  have R : (q:ℝ)*(p*2^e) < 2^e+q*(v*q):=by exact_mod_cast rr
  have m : 0<(2:ℝ)^e:=by positivity
  have bad : |minkowski ((p:ℝ)/q)-(p:ℝ)/q|≤1/(q:ℝ)^2:=by
    rw [value,abs_le]
    constructor <;> field_simp <;> nlinarith only [L,R]
  have inside:=cert.2 exists_question hp pq cell bad
  obtain ⟨lo,hi⟩:=captured_image cert.1 exists_question inside
  refine ⟨inside.den,coordinates inside,?_⟩
  rw [value] at lo hi
  have den : 0<(s.m:ℝ):=by exact_mod_cast inside.mp
  constructor
  · have b : (s.j:ℝ)*2^e ≤ (s.m:ℝ)*v:=by simpa only [mul_comm (v:ℝ)] using (div_le_div_iff₀ den m).mp lo
    exact_mod_cast b
  · have b : (s.m:ℝ)*v ≤ ((s.j:ℝ)+1)*2^e:=by simpa only [mul_comm (v:ℝ)] using (div_le_div_iff₀ m den).mp hi
    exact_mod_cast b
#print axioms confined_integer
#print axioms confined_global
end MinkowskiSeparation.Jump
