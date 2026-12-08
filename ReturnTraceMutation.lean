import UnimodularReturnGap
namespace MinkowskiSeparation.ReturnGap

def FrickeFive (x y z:ℤ):Prop:=x^2+y^2+z^2-x*y*z=5

theorem mutateFricke {x y z:ℤ} (h:FrickeFive x y z):
    FrickeFive z y (y*z-x) ∧ FrickeFive x z (x*z-y):=by
  unfold FrickeFive at *
  constructor <;> linear_combination h

theorem fareyCounts {m n i j:ℤ} (h:i*n-j*m=1):
    (i+j)*n-j*(m+n)=1 ∧ i*(m+n)-(i+j)*m=1:=by
  constructor <;> linear_combination h

theorem parityMutation {m n x y z:ℤ} (odd:m%2=1 ∨ n%2=1)
    (xa:x%2=1-m%2) (yb:y%2=1-n%2) (zc:z%2=1-(m+n)%2):
    (y*z-x)%2=1-(m+2*n)%2 ∧ (x*z-y)%2=1-(2*m+n)%2:=by
  have first:(y*z-x)%2 = ((y%2)*(z%2)%2-x%2)%2:=by
    rw [Int.sub_emod (y*z) x,Int.mul_emod y z]
  have second:(x*z-y)%2 = ((x%2)*(z%2)%2-y%2)%2:=by
    rw [Int.sub_emod (x*z) y,Int.mul_emod x z]
  rw [first,second,xa,yb,zc]
  rcases Int.emod_two_eq_zero_or_one m with hm|hm <;>
    rcases Int.emod_two_eq_zero_or_one n with hn|hn <;>
    rw [hm,hn] <;> omega

theorem growingTraces {x y z:ℤ} (support:3 ≤ min x y) (bound:max x y ≤ z):
    max z y ≤ y*z-x ∧ max x z ≤ x*z-y:=by
  have xx:3 ≤ x:=(le_min_iff.mp support).1
  have yy:3 ≤ y:=(le_min_iff.mp support).2
  have xz: x ≤ z:=(max_le_iff.mp bound).1
  have yz: y ≤ z:=(max_le_iff.mp bound).2
  have pa:=mul_nonneg (show 0 ≤ y-2 by omega) (show 0 ≤ z by omega)
  have pb:=mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ z by omega)
  rw [max_eq_left yz,max_eq_right xz]
  constructor <;> nlinarith

#print axioms mutateFricke
#print axioms fareyCounts
#print axioms parityMutation
#print axioms growingTraces
end MinkowskiSeparation.ReturnGap

