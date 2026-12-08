import ExceptionalFareyGrowth
import IntegerNormalCells
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def meshArea (n j:ℕ):ℕ:=den n j*den n (j+1)

private theorem outer_strip {M a b c d j:ℕ} (det:b*c=a*d+1)
    (left:j*b≤M*a) (right:M*c≤(j+2)*d):M≤2*b*d:=by
  have p:=Nat.mul_le_mul_right d left
  have r:=Nat.mul_le_mul_left b right
  have id:=congrArg (fun k:ℕ=>M*k) det
  nlinarith only [p,r,id]

theorem outer_strip_area {n j:ℕ} (valid:j<2^n)
    (left:j*den n j≤2^n*(vertex n j).1)
    (right:2^n*(vertex n (j+1)).1≤(j+2)*den n (j+1)):2^n≤2*meshArea n j:=by
  unfold meshArea
  rw [←Nat.mul_assoc]
  exact outer_strip (oriented n j valid) left right

theorem outer_strip_area_right {n j:ℕ} (valid:j+1<2^n)
    (left:j*den n (j+1)≤2^n*(vertex n (j+1)).1)
    (right:2^n*(vertex n (j+2)).1≤(j+2)*den n (j+2)):2^n≤2*meshArea n (j+1):=by
  unfold meshArea
  rw [←Nat.mul_assoc]
  exact outer_strip (oriented n (j+1) valid) left right

theorem neighbor_area_bound {n i j:ℕ} (hi:i<2^n) (hj:j<2^n)
    (adj:i+1=j ∨ j+1=i):meshArea n j≤(n+1)^2*meshArea n i:=by
  have prod {a b c d:ℕ} (A:a≤(n+1)*c) (B:b≤(n+1)*d):a*b≤(n+1)^2*(c*d):=by
    calc a*b≤((n+1)*c)*((n+1)*d):=Nat.mul_le_mul A B
         _ = _:=by ring
  rcases adj with rfl|rfl
  · exact prod (ratio n i hi).1 (ratio n (i+1) hj).1
  · exact prod (ratio n j hj).2 (ratio n (j+1) hi).2

theorem address_area_eq {x:ℝ} (xp:0≤x) (xu:x<1) (n:ℕ):
    rayArea (bit x) n=meshArea n (address x n):=by
  unfold rayArea;rw [pair_address xp xu];rfl

#print axioms outer_strip_area
#print axioms neighbor_area_bound
end MinkowskiSeparation.MixedGrowth

