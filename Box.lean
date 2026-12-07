import Lattice

namespace PowerfulLattice

/-- With modulus larger than twice the squared height, the first Euclidean
remainder within the bound is the only possible primitive vector. -/
theorem only_candidate {M H a b u v x z m n : ℤ} (big : 2*H^2<M)
    (rem : 0≤a ∧ a≤H) (prev : H<b) (den : 0<u) (other : 0≤v)
    (det : a*v+b*u=M) (hx : 0<x ∧ x≤H) (hz : -H≤z ∧ z≤H)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (cop : IsCoprime x z) : x=a ∧ z=u := by
  by_cases exceeds : H<u
  · exact (no_short_of_straddle rem.1 prev exceeds other (by omega) hx hz cx cz).elim
  have cross : M*n=u*x-a*z := by rw [←det,cx,cz];ring
  have high : u*x-a*z≤2*H^2 := by
    have ux := mul_le_mul (le_of_not_gt exceeds) hx.2 hx.1.le (show 0≤H by omega)
    have az := mul_le_mul_of_nonneg_left hz.1 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith
  have low : -(2*H^2)≤u*x-a*z := by
    have az := mul_le_mul_of_nonneg_left hz.2 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith [mul_nonneg den.le hx.1.le,sq_nonneg H]
  have pos : 0<M := by nlinarith [sq_nonneg H]
  have zero : n=0 := by
    by_contra! ne
    rcases (lt_or_gt_of_ne ne) with neg|posn
    · nlinarith [mul_nonneg (show 0≤ -n-1 by omega) pos.le]
    · nlinarith [mul_nonneg (show 0≤ n-1 by omega) pos.le]
  subst n
  simp only [zero_mul,add_zero,sub_zero] at cx cz
  have unit := cop.isUnit_of_dvd' (show m∣x from ⟨a,cx⟩) (show m∣z from ⟨u,cz⟩)
  obtain one|minus := Int.isUnit_iff.mp unit
  · simpa [one] using And.intro cx cz
  · rw [minus,neg_one_mul] at cx
    omega

/-- The exact coefficient bounds for all lattice vectors at smaller moduli.
The signed denominator coordinate can use either orientation of the basis. -/
theorem box_limits {M a b u v x z m n H L R : ℤ} (pos : 0<M)
    (a0 : 0<a) (u0 : 0<u) (det : a*v+b*u=M)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (hx : 1≤x ∧ x≤H) (hz : L≤z ∧ z≤R) :
    u-a*R ≤ n*M ∧ n*M≤u*H-a*L ∧
    1-b*n ≤ m*a ∧ m*a ≤ H-b*n ∧ L+v*n ≤ m*u ∧ m*u ≤ R+v*n := by
  have cross : n*M=u*x-a*z := by rw [←det,cx,cz];ring
  rw [cross]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 u0.le, mul_le_mul_of_nonneg_left hz.2 a0.le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 u0.le, mul_le_mul_of_nonneg_left hz.1 a0.le]
  exact ⟨by nlinarith [hx.1],by nlinarith [hx.2],by nlinarith [hz.1],by nlinarith [hz.2]⟩

end PowerfulLattice
