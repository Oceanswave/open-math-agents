import ArithmeticSplitEscape
import BalancedBirthCoordinates
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MinkowskiSeparation.Stern

theorem midpoint_inside {n i:ℕ} (h:splitCandidate n i):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    point n i<z ∧ z<point n (i+1):=by
  obtain ⟨_,_,_,l,r,_⟩:=h
  let s:=mesh n i
  have B:0<(s.b:ℝ):=by exact_mod_cast positive n i
  have D:0<(s.d:ℝ):=by exact_mod_cast positive n (i+1)
  have M:0<(2:ℝ)^(n+1):=by positivity
  change (s.a:ℝ)/s.b<_ ∧ _<(s.c:ℝ)/s.d
  constructor
  · apply (div_lt_div_iff₀ B M).mpr
    rw [pow_succ]
    have e:2*(2:ℝ)^n*s.a<((2*i+1:ℕ):ℝ)*s.b:=by exact_mod_cast l
    linarith only [e,mul_comm (s.a:ℝ) (2^n*2)]
  · apply (div_lt_div_iff₀ M D).mpr
    rw [pow_succ]
    have e:((2*i+1:ℕ):ℝ)*s.d<2*(2:ℝ)^n*s.c:=by exact_mod_cast r
    linarith only [e,mul_comm (s.c:ℝ) (2^n*2)]

theorem first_step_budget {n i k:ℕ} {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (cand:splitCandidate n i)
    (stay:f (((2*i+1:ℕ):ℝ)/2^(n+1))∈splitBand n i)
    (scale:2^(n+1+k)≤(mesh n i).b*(mesh n i).d):
    (k:ℤ)*|leftWeight n i-rightWeight n i| < min (leftWeight n i) (rightWeight n i):=by
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  obtain ⟨L,R⟩:=midpoint_inside cand
  change point n i<z at L
  change z<point n (i+1) at R
  have left:point n i≤f z:=(le_max_right ..).trans ((le_max_right ..).trans stay.1)
  have right:f z≤point n (i+1):=(stay.2.trans (min_le_right ..)).trans (min_le_right ..)
  have w:=width n i cand.1
  change point n (i+1)-point n i=1/((mesh n i).b*(mesh n i).d:ℝ) at w
  have small:|f z-z|<point n (i+1)-point n i:=abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [w] at small
  have product:(2:ℝ)^(n+1+k)≤((mesh n i).b:ℝ)*(mesh n i).d:=by exact_mod_cast scale
  have move:|f z-z|<1/(2:ℝ)^(n+1+k):=small.trans_le (one_div_le_one_div_of_le (by positivity) product)
  obtain ⟨a,b⟩:=(balanced_step hf cand.1 k).mp move
  rcases le_total (leftWeight n i) (rightWeight n i) with le|le
  · rw [min_eq_left le,abs_of_nonpos (sub_nonpos.mpr le)]
    linarith only [b]
  · rw [min_eq_right le,abs_of_nonneg (sub_nonneg.mpr le)]
    linarith only [a]
#print axioms midpoint_inside
#print axioms first_step_budget
end MinkowskiSeparation.MixedGrowth.LocalSplit

