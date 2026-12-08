import ChristoffelTraceRules
import PalindromicSwaps
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump
open scoped NNReal
noncomputable section
abbrev V:=ℝ≥0 × ℝ≥0

def scaled (s:ℝ≥0) (u:V):V:=(s*u.1,s*u.2)
def applyWord (A:Word) (u:V):V:=(A.a*u.1+A.c*u.2,A.b*u.1+A.d*u.2)
def Q (u:V):ℝ≥0:=u.1^2+3*u.1*u.2+u.2^2
def pair (l u:V):ℝ≥0:=l.1*u.1+l.2*u.2
def score (A B:Word) (u l:V):ℝ≥0:=Q (applyWord A u)*pair l (applyWord B u)

theorem apply_mono (A:Word) {u v:V} (h:u ≤ v):applyWord A u ≤ applyWord A v:=by
  obtain ⟨x,y⟩:=h
  constructor  <;> dsimp [applyWord]  <;> gcongr

theorem score_mono (A B:Word) {u v l m:V} (hu:u ≤ v) (hl:l ≤ m):score A B u l ≤ score A B v m:=by
  obtain ⟨a,b⟩:=apply_mono A hu
  obtain ⟨c,d⟩:=apply_mono B hu
  obtain ⟨e,f⟩:=hl
  unfold score Q pair
  gcongr

theorem score_scaled (A B:Word) (s t:ℝ≥0) (u l:V):
    score A B (scaled s u) (scaled t l)=s^3*t*score A B u l:=by
  dsimp [score,Q,pair,applyWord,scaled];ring

/-- The same common scaling applies to the numerator and denominator. -/
def cone (h:ℝ≥0) (e u:V):Prop:=∃ s:ℝ≥0,0 < s ∧ scaled s e ≤ u ∧ u ≤ scaled (h*s) e

theorem compare {h g:ℝ≥0} {e u k l:V} (hu:cone h e u) (hl:cone g k l) (A B C D:Word):
    score A B u l*score C D e k  ≤  h^3*g*(score A B e k*score C D u l):=by
  obtain ⟨s,sp,ul,um⟩:=hu
  obtain ⟨t,tp,ll,lm⟩:=hl
  have upper:=score_mono A B um lm
  have lower:=score_mono C D ul ll
  rw [score_scaled] at upper lower
  have cp:0 < s^3*t:=by positivity
  apply (mul_le_mul_iff_right₀ cp).mp
  calc
    s^3*t*(score A B u l*score C D e k)=score A B u l*(s^3*t*score C D e k):=by ring
    _ ≤ ((h*s)^3*(g*t)*score A B e k)*score C D u l:=mul_le_mul' upper lower
    _=s^3*t*(h^3*g*(score A B e k*score C D u l)):=by ring

theorem slope_cone {z v h:ℝ≥0} (vp:0 < v) (zp:0 < z) (one:1 ≤ h) (a:z ≤ h*v) (b:v ≤ h*z):
    cone h (1,v) (1,z):=by
  by_cases below:v ≤ z
  · refine ⟨1,zero_lt_one,?_,?_⟩
    · exact ⟨by simp [scaled],by simpa [scaled] using below⟩
    · exact ⟨by simpa [scaled] using one,by simpa [scaled] using a⟩
  · have zv:z ≤ v:=le_of_not_ge below
    have s:z/v ≤ 1:=(div_le_one vp).mpr zv
    have hr:1 ≤ h*(z/v):=by rw [←mul_div_assoc];exact (one_le_div vp).mpr b
    refine ⟨z/v,div_pos zp vp,?_,?_⟩
    · exact ⟨by simpa [scaled] using s,by simp [scaled,div_mul_cancel₀ _ vp.ne']⟩
    · refine ⟨by simpa [scaled] using hr,?_⟩
      change z ≤ h*(z/v)*v
      rw [mul_assoc,div_mul_cancel₀ _ vp.ne']
      simpa using mul_le_mul_of_nonneg_right one (zero_le : 0 ≤ z)

theorem flip_cone {h:ℝ≥0} {e u:V} (co:cone h e u):cone h e.swap u.swap:=by
  obtain ⟨s,hs,lo,hi⟩:=co
  exact ⟨s,hs,⟨lo.2,lo.1⟩,⟨hi.2,hi.1⟩⟩

#print axioms compare
#print axioms slope_cone
end
end MinkowskiSeparation.Swaps.Distortion

