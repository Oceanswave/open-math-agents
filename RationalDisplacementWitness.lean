import LiouvilleNine
open private MinkowskiSeparation.Bisection.nine_reverse from FixedPointTangencies
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem relative_flat {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {n i q t:ℕ} (fit:i+2≤2^n) (center:den n (i+1)=q) (ld:den n i≤q) (rd:den n (i+2)≤q)
    (nonfix:f (point n (i+1))≠point n (i+1)) (pow:q<2^t)
    (close:|x-point n (i+1)|<1/((q:ℝ)^2*(t+1))):
    |f x-f (point n (i+1))| < |f (point n (i+1))-point n (i+1)|:=by
  have flat:=flat_near_vertex hf fit center ld rd unit t close
  have gap:=displaced_vertex hf (n:=n) (i:=i+1) (by omega) nonfix
  rw [center] at gap
  rw [pow_add] at flat
  have M:0<(2:ℝ)^n:=by positivity
  have grow:(q:ℝ)<(2:ℝ)^t:=by exact_mod_cast pow
  have pos:=abs_pos.mpr (sub_ne_zero.mpr nonfix)
  by_contra! larger
  have z:=(mul_le_mul_of_nonneg_left larger (show 0≤(2:ℝ)^n*2^t by positivity)).trans flat
  nlinarith only [z,gap,mul_pos M (mul_pos (sub_pos.mpr grow) pos)]

theorem nine_of_rational_displacement {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q:ℕ}
    (pp:0<p) (pq:p<q) (cop:p.Coprime q) (t:ℕ) (grow:q<2^t)
    (rwin:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)) (wwin:2*f ((p:ℝ)/q)-(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (close:2*|f ((p:ℝ)/q)-(p:ℝ)/q|<1/((q:ℝ)^2*(t+1))):hasNine f:=by
  let r:ℝ:=(p:ℝ)/q
  let s:=f r
  let w:=2*s-r
  have half:r∈Ioo (0:ℝ) (1/2):=⟨by linarith [rwin.1],by linarith [rwin.2]⟩
  have ne:s≠r:=by
    intro same
    exact (Orbit.left_irrational hf half same) ⟨(p:ℚ)/q,by simp [r]⟩
  obtain ⟨n,j,sz,birth,center⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz center
  have eq:point (n+1) (2*j+1)=r:=birth
  have fixedNe:f (point (n+1) (2*j+1))≠point (n+1) (2*j+1):=by rwa [eq]
  have unit:w∈Icc (0:ℝ) 1:=⟨by linarith [wwin.1],by linarith [wwin.2]⟩
  have near:|w-point (n+1) (2*j+1)|<1/((q:ℝ)^2*(t+1)):=by
    rw [eq,show w-r=2*(s-r) by dsimp only [w];ring,abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact close
  have small:=relative_flat hf unit fit center ld rd fixedNe grow near
  rw [eq] at small
  change |f w-s| < |s-r| at small
  rcases lt_or_gt_of_ne ne with down|up
  · rw [abs_of_neg (sub_neg.mpr down),abs_lt] at small
    have diff:w<r:=by dsimp only [w];linarith
    have below:w<f w:=by dsimp only [w] at *;linarith only [small.1]
    exact MinkowskiSeparation.Bisection.nine_reverse hf wwin.1 diff rwin.2 below down
  · rw [abs_of_pos (sub_pos.mpr up),abs_lt] at small
    have diff:r<w:=by dsimp only [w];linarith
    have above:f w<w:=by dsimp only [w] at *;linarith only [small.2]
    exact MinkowskiSeparation.Bisection.nine_reverse hf rwin.1 diff wwin.2 up above

#print axioms nine_of_rational_displacement
end MinkowskiSeparation.MixedGrowth

