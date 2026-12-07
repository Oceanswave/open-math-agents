import SeparationMesh
namespace MinkowskiSeparation
open OMA.S_oeis_a048820

def lowQ (Q : ℕ) (s : Box) : Prop := Q < s.b+s.d
def above (s : Box) : Prop :=
  let t:=s.b+s.d
  s.m*s.d+2*t*t*s.m*s.c < 2*t*t*s.j*s.d
def below (s : Box) : Prop :=
  let t:=s.b+s.d
  s.m*s.b+2*t*t*(s.j+1)*s.b < 2*t*t*s.m*s.a
def fixedL (Q : ℕ) (s : Box) : Prop := s.j*s.b=s.a*s.m ∧ 2*s.b*Q < s.m
def fixedR (Q : ℕ) (s : Box) : Prop := (s.j+1)*s.d=s.c*s.m ∧ 2*s.d*Q < s.m

theorem lowQ_sound {Q s} (cut : lowQ Q s) : Good Q s := by
  intro n i hi eq f hf p q hq rect
  have d:=rect.den
  unfold lowQ at cut
  omega

private theorem weak_positive {q t x y l u : ℝ} (ht : 0 < t) (hqt : t≤q) (hx : x≤u) (hy : l≤y)
    (gap : 1/(2*t^2) < l-u) : 1/(2*q^2) < |y-x| := by
  calc
    1/(2*q^2) ≤ 1/(2*t^2) := by gcongr
    _ < l-u := gap
    _ ≤ y-x := by linarith
    _ ≤ |y-x| := le_abs_self _

private theorem weak_negative {q t x y l u : ℝ} (ht : 0 < t) (hqt : t≤q) (hx : l≤x) (hy : y≤u)
    (gap : 1/(2*t^2) < l-u) : 1/(2*q^2) < |y-x| := by
  rw [abs_sub_comm]
  exact weak_positive ht hqt hy hx gap

private theorem control {s n i p q} {f : ℝ→ℝ} (hi : i < 2^n) (es : s=mesh n i)
    (hf : IsMinkowskiQuestionMark f) (h : Interior s p q) :
    (s.j:ℝ)/s.m≤f ((p:ℝ)/q) ∧ f ((p:ℝ)/q)≤((s.j:ℝ)+1)/s.m := by
  subst s
  simpa [mesh] using range_bound hi h hf

theorem above_sound {Q s} (cut : above s) : Good Q s := by
  intro n i hi eq f hf p q hq h
  right
  have b : 0 < (s.b:ℝ):=by exact_mod_cast h.bp
  have d : 0 < (s.d:ℝ):=by exact_mod_cast h.dp
  have m : 0 < (s.m:ℝ):=by exact_mod_cast h.mp
  have qr : 0 < (q:ℝ):=by exact_mod_cast h.qp
  have t : 0 < (s.b:ℝ)+s.d:=by positivity
  have uq : (s.b:ℝ)+s.d≤q:=by exact_mod_cast h.den
  have xu : (p:ℝ)/q≤(s.c:ℝ)/s.d:=(div_le_div_iff₀ qr d).mpr (by exact_mod_cast h.last.le)
  apply weak_positive t uq xu (control hi eq hf h).1
  have g : (s.m:ℝ)*s.d+2*(s.b+s.d:ℝ)*(s.b+s.d)*s.m*s.c < 2*(s.b+s.d:ℝ)*(s.b+s.d)*s.j*s.d:=by exact_mod_cast cut
  field_simp
  nlinarith only [g]

theorem below_sound {Q s} (cut : below s) : Good Q s := by
  intro n i hi eq f hf p q hq h
  right
  have b : 0 < (s.b:ℝ):=by exact_mod_cast h.bp
  have d : 0 < (s.d:ℝ):=by exact_mod_cast h.dp
  have m : 0 < (s.m:ℝ):=by exact_mod_cast h.mp
  have qr : 0 < (q:ℝ):=by exact_mod_cast h.qp
  have t : 0 < (s.b:ℝ)+s.d:=by positivity
  have uq : (s.b:ℝ)+s.d≤q:=by exact_mod_cast h.den
  have xl : (s.a:ℝ)/s.b≤(p:ℝ)/q:=(div_le_div_iff₀ b qr).mpr (by
    rw [mul_comm (p:ℝ)];exact_mod_cast h.first.le)
  apply weak_negative t uq xl (control hi eq hf h).2
  have g : (s.m:ℝ)*s.b+2*(s.b+s.d:ℝ)*(s.b+s.d)*(s.j+1)*s.b < 2*(s.b+s.d:ℝ)*(s.b+s.d)*s.m*s.a:=by exact_mod_cast cut
  field_simp
  nlinarith only [g]

private theorem fixed_endpoint {q b m x y z : ℝ} (hb : 0 < b) (hbq : b≤q) (hm : 0 < m)
    (large : 2*b*q < m) (far : 1/(b*q)≤x-z) (near : y-z≤1/m) :
    1/(2*q^2) < x-y := by
  have qp : 0 < q:=lt_of_lt_of_le hb hbq
  have hp : 0 < 2*b*q:=by positivity
  have a : 1/m < 1/(2*b*q):=one_div_lt_one_div_of_lt hp large
  have c : 1/(b*q)=2*(1/(2*b*q)):=by field_simp
  calc
    1/(2*q^2) ≤ 1/(2*b*q) := by
      apply one_div_le_one_div_of_le hp
      rw [pow_two];nlinarith only [mul_le_mul_of_nonneg_right hbq qp.le]
    _ < x-y := by linarith only [c,a,far,near]

theorem fixedL_sound {Q s} (cut : fixedL Q s) : Good Q s := by
  intro n i hi eq f hf p q hQ h
  right
  obtain ⟨fixed,large⟩:=cut
  have b : 0 < (s.b:ℝ):=by exact_mod_cast h.bp
  have m : 0 < (s.m:ℝ):=by exact_mod_cast h.mp
  have qr : 0 < (q:ℝ):=by exact_mod_cast h.qp
  have bound : s.b≤q:=le_trans (Nat.le_add_right ..) h.den
  have bg : 2*s.b*q < s.m:=lt_of_le_of_lt (Nat.mul_le_mul_left _ hQ) large
  have fe : (s.j:ℝ)/s.m=(s.a:ℝ)/s.b:=(div_eq_div_iff m.ne' b.ne').mpr (by exact_mod_cast fixed)
  have near:= (control hi eq hf h).2
  have first : (s.a:ℝ)*q+1≤(s.b:ℝ)*p:=by exact_mod_cast h.first
  have gap : 1/(2*(q:ℝ)^2) < (p:ℝ)/q-f ((p:ℝ)/q):=by
    apply fixed_endpoint (z:=(s.a:ℝ)/s.b) b (by exact_mod_cast bound) m (by exact_mod_cast bg)
    · field_simp
      linarith only [first]
    · rw [←fe]
      rw [add_div] at near
      linarith only [near]
  exact gap.trans_le (by rw [abs_sub_comm];exact le_abs_self _)

theorem fixedR_sound {Q s} (cut : fixedR Q s) : Good Q s := by
  intro n i hi eq f hf p q hQ h
  right
  obtain ⟨fixed,large⟩:=cut
  have d : 0 < (s.d:ℝ):=by exact_mod_cast h.dp
  have m : 0 < (s.m:ℝ):=by exact_mod_cast h.mp
  have qr : 0 < (q:ℝ):=by exact_mod_cast h.qp
  have bound : s.d≤q:=le_trans (Nat.le_add_left ..) h.den
  have bg : 2*s.d*q < s.m:=lt_of_le_of_lt (Nat.mul_le_mul_left _ hQ) large
  have fe : ((s.j:ℝ)+1)/s.m=(s.c:ℝ)/s.d:=(div_eq_div_iff m.ne' d.ne').mpr (by exact_mod_cast fixed)
  have near:=(control hi eq hf h).1
  have last : (p:ℝ)*s.d+1≤(s.c:ℝ)*q:=by exact_mod_cast h.last
  have gap : 1/(2*(q:ℝ)^2) < f ((p:ℝ)/q)-(p:ℝ)/q:=by
    have tmp:=fixed_endpoint (q:=(q:ℝ)) (x:= -((p:ℝ)/q)) (y:= -(f ((p:ℝ)/q))) (z:= -((s.c:ℝ)/s.d)) d (by exact_mod_cast bound) m (by exact_mod_cast bg) 
      (by field_simp;linarith only [last])
      (by rw [←fe,add_div];linarith only [near])
    linarith only [tmp]
  exact gap.trans_le (le_abs_self _)
end MinkowskiSeparation

