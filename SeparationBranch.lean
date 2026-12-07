import SeparationPruning
namespace MinkowskiSeparation
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh

def exceptionalPair (a b : ℕ) : Prop := 2*a=b ∨ 7*a=3*b ∨ 19*a=8*b ∨ 7*a=4*b ∨ 19*a=11*b
def midPass (s : Box) : Prop :=
  let u:=s.a+s.c
  let t:=s.b+s.d
  let j:=2*s.j+1
  let m:=2*s.m
  exceptionalPair u t ∨ m+2*t*m*u < 2*t*t*j ∨ m+2*t*t*j < 2*t*m*u

private theorem exceptional_sound {a b : ℕ} (h : exceptionalPair a b) (hb : 0<b) : Except ((a:ℝ)/b) := by
  have bpos : 0<(b:ℝ):=by exact_mod_cast hb
  rcases h with h|h|h|h|h
  · left;apply (div_eq_div_iff bpos.ne' (by norm_num)).mpr;exact_mod_cast (by nlinarith only [h] : a*2=1*b)
  · right;left;apply (div_eq_div_iff bpos.ne' (by norm_num)).mpr;exact_mod_cast (by nlinarith only [h] : a*7=3*b)
  · right;right;left;apply (div_eq_div_iff bpos.ne' (by norm_num)).mpr;exact_mod_cast (by nlinarith only [h] : a*19=8*b)
  · right;right;right;left;apply (div_eq_div_iff bpos.ne' (by norm_num)).mpr;exact_mod_cast (by nlinarith only [h] : a*7=4*b)
  · right;right;right;right;apply (div_eq_div_iff bpos.ne' (by norm_num)).mpr;exact_mod_cast (by nlinarith only [h] : a*19=11*b)

private theorem mid_value {s n i} {f : ℝ→ℝ} (hi : i<2^n) (es : s=mesh n i) (hf : IsMinkowskiQuestionMark f) :
    f (((s.a+s.c:ℕ):ℝ)/(s.b+s.d:ℕ))=((2*s.j+1:ℕ):ℝ)/(2*s.m:ℕ) := by
  subst s
  have h:= (mesh_value hf (show 2*i+1≤2^(n+1) by rw [pow_succ];omega)).2
  simpa [mesh,point,odd_vertex,add,pow_succ,mul_comm (2:ℝ)] using h

private theorem mid_sound {s p q} (h : Interior s p q) (cut : midPass s)
    (eqv : p*(s.b+s.d)=(s.a+s.c)*q) {n i} (hi : i<2^n) (es : s=mesh n i)
    {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    Except ((p:ℝ)/q) ∨ 1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  let u:=s.a+s.c
  let t:=s.b+s.d
  let j:=2*s.j+1
  let m:=2*s.m
  have tp : 0<t:=Nat.add_pos_left h.bp _
  have mp : 0 < m:=Nat.mul_pos (by decide) h.mp
  have qr : 0<(q:ℝ):=by exact_mod_cast h.qp
  have tr : 0<(t:ℝ):=by exact_mod_cast tp
  have mr : 0<(m:ℝ):=by exact_mod_cast mp
  have tq : (t:ℝ)≤q:=by exact_mod_cast h.den
  have same : (p:ℝ)/q=(u:ℝ)/t:=(div_eq_div_iff qr.ne' tr.ne').mpr (by exact_mod_cast eqv)
  rw [same]
  rcases cut with exception|above|below
  · exact Or.inl (exceptional_sound exception tp)
  · right
    rw [show f ((u:ℝ)/t)=(j:ℝ)/m from mid_value hi es hf]
    calc
      1/(2*(q:ℝ)^2) ≤ 1/(2*(t:ℝ)^2) := by gcongr
      _ < (j:ℝ)/m-(u:ℝ)/t := by
        have g : (m:ℝ)+2*t*m*u < 2*(t:ℝ)*t*j:=by exact_mod_cast above
        field_simp
        nlinarith only [g]
      _ ≤ _ := le_abs_self _
  · right
    rw [show f ((u:ℝ)/t)=(j:ℝ)/m from mid_value hi es hf,abs_sub_comm]
    calc
      1/(2*(q:ℝ)^2) ≤ 1/(2*(t:ℝ)^2) := by gcongr
      _ < (u:ℝ)/t-(j:ℝ)/m := by
        have g : (m:ℝ)+2*(t:ℝ)*t*j < 2*t*m*u:=by exact_mod_cast below
        field_simp
        nlinarith only [g]
      _ ≤ _ := le_abs_self _

theorem branch {Q s} (mid : midPass s) (hl : Good Q s.left) (hr : Good Q s.right) : Good Q s := by
  intro n i hi es f hf p q hq h
  rcases lt_trichotomy (p*(s.b+s.d)) ((s.a+s.c)*q) with l|e|r
  · apply hl (n:=n+1) (i:=2*i) (by rw [pow_succ];omega) (by rw [mesh_left,←es]) hf p q hq
    exact ⟨h.bp,Nat.add_pos_left h.bp _,Nat.mul_pos (by decide) h.mp,h.qp,h.first,l,
      (by change s.b*(s.a+s.c)=s.a*(s.b+s.d)+1;nlinarith only [h.determinant])⟩
  · exact mid_sound h mid e hi es hf
  · apply hr (n:=n+1) (i:=2*i+1) (by rw [pow_succ];omega) (by rw [mesh_right,←es]) hf p q hq
    exact ⟨Nat.add_pos_left h.bp _,h.dp,Nat.mul_pos (by decide) h.mp,h.qp,(by simpa only [Box.right,Nat.mul_comm p] using r),h.last,
      (by change (s.b+s.d)*s.c=(s.a+s.c)*s.d+1;nlinarith only [h.determinant])⟩

theorem from_root {Q} (h : Good Q root) {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f)
    {p q : ℕ} (hp : 0<p) (hpq : p<q) (hq : q≤Q) :
    Except ((p:ℝ)/q) ∨ 1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| :=
  h (n:=0) (i:=0) (by decide) rfl hf p q hq
    ⟨by decide,by decide,by decide,by omega,by simpa [root] using hp,by simpa [root] using hpq,by decide⟩
#print axioms from_root
end MinkowskiSeparation

