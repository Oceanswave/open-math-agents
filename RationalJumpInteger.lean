import GlobalRationalJump
namespace MinkowskiSeparation.Jump
open MinkowskiConstruction MinkowskiLocalSlopes.Mesh.Orbit MinkowskiSeparation.Strong
theorem integer_separation {s:Box} (cert:Certified s) {K:ℕ} (cut:K<s.b+s.d) {Q : ℕ→ℕ→ℕ×ℕ} (hQ:Laws Q) {p q:ℕ} (budget:q≤K)
    (left:27549*q<65536*p) (right:65536*p<27550*q) :
    let z:=Q p q
    2^z.2+q*(p*2^z.2) < q*(z.1*q) ∨ 2^z.2+q*(z.1*q) < q*(p*2^z.2) := by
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
  have gap:=strong_separation cert cut exists_question hp pq budget cell
  rw [question_eq exists_question p q qp pq.le] at gap
  rw [unique_recursion hQ p q]
  generalize h : question p q=z at gap ⊢
  obtain ⟨v,e⟩:=z
  change 1/(q:ℝ)^2 < |(v:ℝ)/2^e-(p:ℝ)/q| at gap
  change 2^e+q*(p*2^e)<q*(v*q) ∨ 2^e+q*(v*q)<q*(p*2^e)
  have mp : 0<(2:ℝ)^e:=by positivity
  rcases lt_abs.mp gap with a|b
  · left
    field_simp at a
    exact_mod_cast (by nlinarith only [a] : (2:ℝ)^e+q*(p*2^e)<q*(v*q))
  · right
    field_simp at b
    exact_mod_cast (by nlinarith only [b] : (2:ℝ)^e+q*(v*q)<q*(p*2^e))
#print axioms integer_separation
end MinkowskiSeparation.Jump
