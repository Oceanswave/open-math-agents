import SeparationChecker
open private MinkowskiSeparation.control from SeparationPruning
namespace MinkowskiSeparation
open OMA.S_oeis_a048820

def FanL (s : Box) : Prop := s.j*s.b=s.a*s.m ∧ 2*s.b*(s.b+s.d) ≤ s.m
def FanR (s : Box) : Prop := (s.j+1)*s.d=s.c*s.m ∧ 2*s.d*(s.b+s.d) ≤ s.m
private theorem left_persists {s : Box} (fixed : FanL s) : FanL s.left := by
  obtain ⟨f,h⟩:=fixed
  change (2*s.j)*s.b=s.a*(2*s.m) ∧ 2*s.b*(s.b+(s.b+s.d))≤2*s.m
  constructor
  · nlinarith only [f]
  · nlinarith only [h,Nat.zero_le (s.b*s.d)]
private theorem right_persists {s : Box} (fixed : FanR s) : FanR s.right := by
  obtain ⟨f,h⟩:=fixed
  change (2*s.j+1+1)*s.d=s.c*(2*s.m) ∧ 2*s.d*((s.b+s.d)+s.d)≤2*s.m
  constructor
  · nlinarith only [f]
  · nlinarith only [h,Nat.zero_le (s.b*s.d)]

private theorem separated {q b x y z : ℝ} (bp : 0<b) (bound : b<q)
    (away : 1/(b*q)≤x-z) (slope : 2*(y-z)≤x-z) :
    1/(2*q^2)<x-y := by
  have qp:=bp.trans bound
  have denom : 2*b*q<2*q^2:=by nlinarith only [mul_lt_mul_of_pos_right bound qp]
  have tight:=one_div_lt_one_div_of_lt (by positivity : 0<2*b*q) denom
  have half : 2*(1/(2*b*q))=1/(b*q):=by field_simp
  linarith only [tight,half,away,slope]

private theorem left_far {s n i p q} {f : ℝ→ℝ} (hi : i<2^n) (es : s=mesh n i)
    (hf : IsMinkowskiQuestionMark f) (h : Interior s p q) (fixed : FanL s)
    (outer : (s.a+s.c)*q≤p*(s.b+s.d)) :
    1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  obtain ⟨fx,big⟩:=fixed
  have bp : 0<(s.b:ℝ):=by exact_mod_cast h.bp
  have dp : 0<(s.d:ℝ):=by exact_mod_cast h.dp
  have mp : 0<(s.m:ℝ):=by exact_mod_cast h.mp
  have qp : 0<(q:ℝ):=by exact_mod_cast h.qp
  have tp : 0<(s.b:ℝ)+s.d:=by positivity
  have center : ((s.a:ℝ)+s.c)/((s.b:ℝ)+s.d)≤(p:ℝ)/q:=(div_le_div_iff₀ tp qp).mpr (by exact_mod_cast outer)
  have y:=(MinkowskiSeparation.control hi es hf h).2
  have base : (s.j:ℝ)/s.m=(s.a:ℝ)/s.b:=(div_eq_div_iff mp.ne' bp.ne').mpr (by exact_mod_cast fx)
  rw [add_div,base] at y
  have det : (s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast h.determinant
  have dist : ((s.a:ℝ)+s.c)/(s.b+s.d)-(s.a:ℝ)/s.b=1/(s.b*(s.b+s.d):ℝ):=by field_simp;linarith only [det]
  have large : 2*(s.b:ℝ)*(s.b+s.d) ≤ s.m:=by exact_mod_cast big
  have sm : 2*(1/(s.m:ℝ))≤1/(s.b*(s.b+s.d):ℝ):=by field_simp;linarith only [large]
  have lo : (s.a:ℝ)*q+1≤(s.b:ℝ)*p:=by exact_mod_cast h.first
  have bound : s.b<q:=by have d:=h.dp;have den:=h.den;omega
  have result:=separated (x:=(p:ℝ)/q) (y:=f ((p:ℝ)/q)) (z:=(s.a:ℝ)/s.b)
    bp (show (s.b:ℝ)<q by exact_mod_cast bound) (by field_simp;linarith only [lo])
    (by linarith only [center,y,dist,sm])
  exact result.trans_le (by rw [abs_sub_comm];exact le_abs_self _)

private theorem right_far {s n i p q} {f : ℝ→ℝ} (hi : i<2^n) (es : s=mesh n i)
    (hf : IsMinkowskiQuestionMark f) (h : Interior s p q) (fixed : FanR s)
    (outer : p*(s.b+s.d)≤(s.a+s.c)*q) :
    1/(2*(q:ℝ)^2) < |f ((p:ℝ)/q)-(p:ℝ)/q| := by
  obtain ⟨fx,big⟩:=fixed
  have bp : 0<(s.b:ℝ):=by exact_mod_cast h.bp
  have dp : 0<(s.d:ℝ):=by exact_mod_cast h.dp
  have mp : 0<(s.m:ℝ):=by exact_mod_cast h.mp
  have qp : 0<(q:ℝ):=by exact_mod_cast h.qp
  have tp : 0<(s.b:ℝ)+s.d:=by positivity
  have center : (p:ℝ)/q≤((s.a:ℝ)+s.c)/(s.b+s.d):=(div_le_div_iff₀ qp tp).mpr (by exact_mod_cast outer)
  have y:=(MinkowskiSeparation.control hi es hf h).1
  have base : ((s.j:ℝ)+1)/s.m=(s.c:ℝ)/s.d:=(div_eq_div_iff mp.ne' dp.ne').mpr (by exact_mod_cast fx)
  rw [add_div] at base
  have det : (s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast h.determinant
  have dist : (s.c:ℝ)/s.d-((s.a:ℝ)+s.c)/(s.b+s.d)=1/(s.d*(s.b+s.d):ℝ):=by field_simp;linarith only [det]
  have large : 2*(s.d:ℝ)*(s.b+s.d) ≤ s.m:=by exact_mod_cast big
  have sm : 2*(1/(s.m:ℝ))≤1/(s.d*(s.b+s.d):ℝ):=by field_simp;linarith only [large]
  have last : (p:ℝ)*s.d+1≤(s.c:ℝ)*q:=by exact_mod_cast h.last
  have bound : s.d<q:=by have b:=h.bp;have den:=h.den;omega
  have result:=separated (x:=-((p:ℝ)/q)) (y:= -(f ((p:ℝ)/q))) (z:=-((s.c:ℝ)/s.d))
    dp (show (s.d:ℝ)<q by exact_mod_cast bound) (by field_simp;linarith only [last])
    (by linarith only [center,y,base,dist,sm])
  have gap : 1/(2*(q:ℝ)^2)<f ((p:ℝ)/q)-(p:ℝ)/q:=by linarith only [result]
  exact gap.trans_le (le_abs_self _)

theorem fan_left {s Q} (fixed : FanL s) : Good Q s := by
  suffices aux : ∀ w : ℕ, ∀ t : Box, Q+1-(t.b+t.d)=w → FanL t → Good Q t from @aux _ s rfl fixed
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih=>
    intro t weight keep n i hi es f hf p q hq h
    by_cases small : p*(t.b+t.d)<(t.a+t.c)*q
    · have b:=h.bp;have den:=h.den
      have less : Q+1-(t.left.b+t.left.d)<w:=by simp only [Box.left];omega
      apply ih _ less t.left rfl (left_persists keep) (n:=n+1) (i:=2*i) (by rw [pow_succ];omega) (by rw [mesh_left,←es]) hf p q hq
      exact ⟨h.bp,Nat.add_pos_left h.bp _,Nat.mul_pos (by decide) h.mp,h.qp,h.first,small,
        (by change t.b*(t.a+t.c)=t.a*(t.b+t.d)+1;nlinarith only [h.determinant])⟩
    · exact Or.inr (left_far hi es hf h keep (by omega))

theorem fan_right {s Q} (fixed : FanR s) : Good Q s := by
  suffices aux : ∀ w : ℕ, ∀ t : Box, Q+1-(t.b+t.d)=w → FanR t → Good Q t from @aux _ s rfl fixed
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih=>
    intro t weight keep n i hi es f hf p q hq h
    by_cases small : (t.a+t.c)*q<p*(t.b+t.d)
    · have d:=h.dp;have den:=h.den
      have less : Q+1-(t.right.b+t.right.d)<w:=by simp only [Box.right];omega
      apply ih _ less t.right rfl (right_persists keep) (n:=n+1) (i:=2*i+1) (by rw [pow_succ];omega) (by rw [mesh_right,←es]) hf p q hq
      exact ⟨Nat.add_pos_left h.bp _,h.dp,Nat.mul_pos (by decide) h.mp,h.qp,(by simpa only [Box.right,Nat.mul_comm p] using small),h.last,
        (by change (t.b+t.d)*t.c=(t.a+t.c)*t.d+1;nlinarith only [h.determinant])⟩
    · exact Or.inr (right_far hi es hf h keep (by omega))
#print axioms fan_left
#print axioms fan_right
end MinkowskiSeparation

