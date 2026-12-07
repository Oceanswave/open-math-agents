import ResidualIntegerGap
import NontrivialFixedIrrational
open private MinkowskiSeparation.Strong.question_laws from ResidualIntegerGap
namespace MinkowskiSeparation.Strong
open MinkowskiLocalSlopes.Mesh.Orbit MinkowskiConstruction

theorem question_scale {t:ℕ} (ht:0<t) (p q:ℕ) : question (p*t) (q*t)=question p q := by
  have le (a b:ℕ) : a*t≤b*t ↔ a≤b:=⟨fun h=>Nat.le_of_mul_le_mul_right h ht,fun h=>Nat.mul_le_mul_right t h⟩
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    conv_lhs=>rw [question]
    conv_rhs=>rw [question]
    simp only [Nat.mul_eq_zero,ht.ne',or_false,le,←Nat.mul_assoc 2 p t,←Nat.sub_mul]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [ih (q-p) (by omega)]
        · rw [ih p (by omega)]

theorem depth_le (p q:ℕ) : (question p q).2≤q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih=>
    rw [question]
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · have h:=ih (q-p) (by omega) p
          dsimp only;omega
        · have h:=ih p (by omega) (2*p-q)
          dsimp only;omega

private theorem different {p q:ℕ} (l:27549*q<65536*p) (r:65536*p<27550*q) :
    (question p q).1*q≠p*2^(question p q).2 := by
  have qp : 0<q:=by omega
  have hp : 0<p:=by omega
  have pq : p≤q:=by omega
  have qr : 0<(q:ℝ):=by exact_mod_cast qp
  have positive : 0<(p:ℝ):=by exact_mod_cast hp
  have half : (p:ℝ)/q<1/2:= (div_lt_iff₀ qr).mpr (by
    have small : 2*p<q:=by omega
    have small' : 2*(p:ℝ)<q:=by exact_mod_cast small
    linarith)
  intro same
  have value:=question_eq exists_question p q qp pq
  have fixed : minkowski ((p:ℝ)/q)=(p:ℝ)/q:=value.trans (by
    unfold dyad
    apply (div_eq_div_iff (by positivity) qr.ne').mpr
    exact_mod_cast same)
  have irr:=left_irrational exists_question ⟨div_pos positive qr,half⟩ fixed
  exact irr ⟨(p:ℚ)/q,by push_cast;rfl⟩

private theorem fail_scale (m x y g:ℕ) (pos:0<g) :
    outside m x y → outside m (g*x) (g*y) := by
  intro gap
  have inc : m≤g*m:=by simpa only [Nat.one_mul] using Nat.mul_le_mul_right m pos
  rcases gap with h|h
  · left
    have b:=Nat.mul_le_mul_left g h
    rw [Nat.mul_add] at b;omega
  · right
    have b:=Nat.mul_le_mul_left g h
    rw [Nat.mul_add] at b;omega

theorem scale_separates {p q t:ℕ} (ht:0<t) (h:separates p q (question p q)) :
    separates (p*t) (q*t) (question (p*t) (q*t)) := by
  rw [question_scale ht]
  unfold separates at h ⊢
  have gap:=fail_scale _ _ _ (t*t) (Nat.mul_pos ht ht) h
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using gap

private theorem short_den {a b q w:ℕ} (ne:a≠b) (bad:¬outside w (q*a) (q*b)) : q<w := by
  have l : q*a<w+q*b:=lt_of_not_ge fun e=>bad (Or.inl e)
  have r : q*b<w+q*a:=lt_of_not_ge fun e=>bad (Or.inr e)
  rcases lt_or_gt_of_ne ne with lo|hi
  · have h:=Nat.mul_le_mul_left q (show a+1≤b by omega)
    rw [Nat.mul_add,Nat.mul_one] at h;omega
  · have h:=Nat.mul_le_mul_left q (show b+1≤a by omega)
    rw [Nat.mul_add,Nat.mul_one] at h;omega

theorem scaled_failure {p q t:ℕ} (ht:0<t) (l:27549*q<65536*p) (r:65536*p<27550*q)
    (failure:¬separates (p*t) (q*t) (question (p*t) (q*t))) : 2^8192<q ∧ q*t<2^q := by
  have rest : ¬separates p q (question p q):=fun h=>failure (scale_separates ht h)
  have fullbad : let z:=question p q
      q*(z.1*q)<2^z.2+q*(p*2^z.2) ∧ q*(p*2^z.2)<2^z.2+q*(z.1*q):=
    ⟨lt_of_not_ge (fun e=>rest (Or.inl e)),lt_of_not_ge (fun e=>rest (Or.inr e))⟩
  refine ⟨(natural_witness_cell ?_ l r fullbad).1,?_⟩
  · exact MinkowskiSeparation.Strong.question_laws
  have Left : 27549*(q*t)<65536*(p*t):=by simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right l ht
  have Right : 65536*(p*t)<27550*(q*t):=by simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right r ht
  have n:=different Left Right
  have h:=short_den n failure
  rw [question_scale ht] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (depth_le p q))
#print axioms scaled_failure
end MinkowskiSeparation.Strong

