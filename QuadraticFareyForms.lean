import RealFareyConjugacy
namespace MinkowskiSeparation.Quadratic
open MinkowskiLocalSlopes.Mesh
structure Form where
  l : ℤ
  e : ℤ
  r : ℤ
  deriving DecidableEq

def valZ (q:Form) (a b:ℤ) := q.l*a^2+q.e*a*b+q.r*b^2
noncomputable def valR (q:Form) (a b:ℝ) := (q.l:ℝ)*a^2+(q.e:ℝ)*a*b+(q.r:ℝ)*b^2
def disc (q:Form) := q.e^2-4*q.l*q.r

def pull (q:Form) (s:Box) : Form :=
  ⟨valZ q s.a s.b,2*q.l*s.a*s.c+q.e*((s.a:ℤ)*s.d+(s.b:ℤ)*s.c)+2*q.r*s.b*s.d,valZ q s.c s.d⟩

theorem pull_disc {q:Form} {s:Box} (det:s.b*s.c=s.a*s.d+1) : disc (pull q s)=disc q:=by
  have det' : (s.b:ℤ)*s.c-(s.a:ℤ)*s.d=1:=by
    have z : (s.b:ℤ)*s.c=s.a*s.d+1:=by exact_mod_cast det
    linarith
  calc
    disc (pull q s)=disc q*((s.b:ℤ)*s.c-s.a*s.d)^2:=by unfold pull disc valZ;ring
    _=_:=by rw [det'];ring

theorem pull_eval (q:Form) (s:Box) (u v:ℝ) :
    valR (pull q s) u v=valR q ((s.a:ℝ)*u+s.c*v) ((s.b:ℝ)*u+s.d*v):=by
  unfold pull valR valZ;push_cast;ring

private theorem coeff_bounds' {l r e D:ℤ} (lo:0<l) (neg:r<0) (d:D=e^2-4*l*r) :
    -D≤l ∧ l≤D ∧ -D≤r ∧ r≤D ∧ -D≤e ∧ e≤D:=by
  have l1 : 1≤l:=by omega
  have r1 : 1≤ -r:=by omega
  have m1:=mul_nonneg (sub_nonneg.mpr l1) (show 0≤ -r by omega)
  have m2:=mul_nonneg (sub_nonneg.mpr r1) lo.le
  have m3:=mul_pos lo (show 0< -r by omega)
  have ec : e≤e^2+1 ∧ -e≤e^2+1:=⟨by nlinarith [sq_nonneg (e-1)],by nlinarith [sq_nonneg (e+1)]⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith only [m1,m2,m3,d,sq_nonneg e,ec.1,ec.2,lo,neg]

theorem bounded_coefficients {q:Form} (sg:q.l*q.r<0) :
    -disc q≤q.l ∧ q.l≤disc q ∧ -disc q≤q.e ∧ q.e≤disc q ∧ -disc q≤q.r ∧ q.r≤disc q:=by
  rcases (mul_neg_iff.mp sg) with ⟨lp,rn⟩|⟨ln,rp⟩
  · obtain ⟨a,b,c,d,e,f⟩:=coeff_bounds' (e:=q.e) lp rn (show disc q=q.e^2-4*q.l*q.r from rfl)
    exact ⟨a,b,e,f,c,d⟩
  · obtain ⟨a,b,c,d,e,f⟩:=coeff_bounds' (e:=q.e) rp ln (show disc q=q.e^2-4*q.r*q.l by unfold disc;ring)
    exact ⟨c,d,e,f,a,b⟩

theorem positive_root_unique {q:Form} {x y:ℝ} (sg:q.l*q.r<0) (xp:0<x) (yp:0<y)
    (fx:valR q 1 x=0) (fy:valR q 1 y=0) : x=y:=by
  have sg' : (q.l:ℝ)*q.r<0:=by exact_mod_cast sg
  by_contra neq
  have eq : (x-y)*((q.e:ℝ)+q.r*(x+y))=0:=by
    unfold valR at fx fy;linear_combination fx-fy
  have lin:=(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr neq)
  have prod : (q.l:ℝ)=q.r*(x*y):=by unfold valR at fx;linear_combination fx-x*lin
  rw [prod] at sg'
  nlinarith only [sg',mul_nonneg (sq_nonneg (q.r:ℝ)) (mul_pos xp yp).le]
#print axioms pull_disc
#print axioms bounded_coefficients
#print axioms positive_root_unique
end MinkowskiSeparation.Quadratic
