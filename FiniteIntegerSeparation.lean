import StrongSeparation8192
import QuestionExistence
import RationalOrbit
namespace MinkowskiSeparation.Strong
open MinkowskiConstruction MinkowskiLocalSlopes.Mesh.Orbit

def Laws (Q : ℕ→ℕ→ℕ×ℕ) : Prop :=
  (∀ q,Q 0 q=(0,0)) ∧ (∀ p q,0<p → q≤p → Q p q=(1,0)) ∧
  (∀ p q,0<p → p<q → 2*p≤q → let v:=Q p (q-p); Q p q=(v.1,v.2+1)) ∧
  (∀ p q,0<p → p<q → q<2*p → let v:=Q (2*p-q) p; Q p q=(2^v.2+v.1,v.2+1))

theorem unique_recursion {Q : ℕ→ℕ→ℕ×ℕ} (laws:Laws Q) (p q : ℕ) : Q p q=question p q := by
  obtain ⟨zero,one,left,right⟩:=laws
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    conv_rhs=>rw [question]
    split
    · rename_i hp;subst p;exact zero q
    · split
      · rename_i hpq;exact one p q (by omega) hpq
      · split
        · rename_i side
          rw [left p q (by omega) (by omega) side,ih (q-p) (by omega)]
        · rename_i side
          rw [right p q (by omega) (by omega) (by omega),ih p (by omega)]

theorem integer_gap8192 {Q : ℕ→ℕ→ℕ×ℕ} (hQ:Laws Q) {p q:ℕ} (budget:q≤2^8192)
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
  have gap:=local_gap8192 exists_question hp pq budget cell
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
#print axioms integer_gap8192
end MinkowskiSeparation.Strong

