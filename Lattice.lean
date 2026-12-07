import Mathlib

namespace PowerfulLattice

/-- Two primitive positive points in the same slope class agree when the
determinant modulus exceeds the square of the search height. -/
theorem unique_short {M t h x y u v : ℕ} (large : h*h < M)
    (xy : x ≤ h ∧ y ≤ h) (uv : u ≤ h ∧ v ≤ h) (hy : 0<y) (hv : 0<v)
    (p : x.Coprime y) (q : u.Coprime v)
    (c : x ≡ t*y [MOD M]) (d : u ≡ t*v [MOD M]) : x=u ∧ y=v := by
  have congr : x*v ≡ u*y [MOD M] := by
    calc
      x*v ≡ (t*y)*v [MOD M] := c.mul_right v
      _ = (t*v)*y := by ring
      _ ≡ u*y [MOD M] := d.symm.mul_right y
  have cross : x*v=u*y := by
    change (x*v)%M=(u*y)%M at congr
    rwa [Nat.mod_eq_of_lt ((Nat.mul_le_mul xy.1 uv.2).trans_lt large),
      Nat.mod_eq_of_lt ((Nat.mul_le_mul uv.1 xy.2).trans_lt large)] at congr
  have a : y ∣ v := p.symm.dvd_mul_left.mp (cross ▸ dvd_mul_left y u)
  have b : v ∣ y := q.symm.dvd_mul_left.mp (cross.symm ▸ dvd_mul_left v x)
  have yy := Nat.dvd_antisymm a b
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right hy cross,rfl⟩


/-- In a primitive solution, the denominator is invertible and determines a
fourth root of minus one modulo the cube of the squarefree part. -/
theorem fourth_root_slope {M x y : ℕ} (pos : 0<M) (cop : x.Coprime y)
    (div : M ∣ x^4+y^4) : ∃ t : ℕ, t<M ∧ M ∣ t^4+1 ∧ x ≡ t*y [MOD M] := by
  have invert : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p prime py pm
    have ys : p ∣ y^4 := dvd_pow py (by decide)
    have xs : p ∣ x^4 := (Nat.dvd_add_iff_left ys).mpr (pm.trans div)
    exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt (prime.dvd_of_dvd_pow xs) py) cop
  letI : NeZero M := ⟨pos.ne'⟩
  let w : ZMod M := (x:ZMod M)*(y:ZMod M)⁻¹
  have inv := ZMod.coe_mul_inv_eq_one y invert
  have line : w*(y:ZMod M)=x := by
    dsimp [w];rw [mul_assoc,mul_comm _ (y:ZMod M),inv,mul_one]
  have base : (x:ZMod M)^4+(y:ZMod M)^4=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have root : w^4+1=0 := calc
    _ = ((x:ZMod M)^4+(y:ZMod M)^4)*((y:ZMod M)⁻¹)^4 := by
      dsimp [w]
      rw [mul_pow,add_mul,← mul_pow (y:ZMod M) ((y:ZMod M)⁻¹),inv,one_pow]
    _ = _ := by rw [base,zero_mul]
  refine ⟨w.val,w.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val] using root
  · simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using line.symm


/-- A pair of extended Euclidean remainders with determinant equal to
the modulus generates all vectors in the congruence class. -/
theorem basis_covers {M t a b u v x y i j k : ℤ} (nz : M≠0)
    (first : a=t*u+M*i) (second : b= -t*v+M*j) (point : x=t*y+M*k)
    (det : a*v+b*u=M) :
    ∃ m n : ℤ, x=m*a+n*b ∧ y=m*u-n*v := by
  let m := k*v+j*y
  let n := u*k-i*y
  have mx : M*m=x*v+b*y := by dsimp [m];rw [point,second];ring
  have nx : M*n=u*x-a*y := by dsimp [n];rw [point,first];ring
  refine ⟨m,n,?_,?_⟩
  · apply (mul_right_inj' nz).mp
    calc M*x = x*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*a+(M*n)*b := by rw [mx,nx];ring
         _ = M*(m*a+n*b) := by ring
  · apply (mul_right_inj' nz).mp
    calc M*y = y*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*u-(M*n)*v := by rw [mx,nx];ring
         _ = M*(m*u-n*v) := by ring

/-- If the previous remainder and the new denominator both exceed the
height, the basis cell certifies that its box contains no positive point. -/
theorem no_short_of_straddle {a b u v H m n x y : ℤ}
    (ha : 0≤a) (hb : H<b) (hu : H<u) (hv : 0≤v) (hH : 0≤H)
    (hx : 0<x ∧ x≤H) (hy : -H≤y ∧ y≤H)
    (ex : x=m*a+n*b) (ey : y=m*u-n*v) : False := by
  by_cases mm : 0 ≤ m
  · by_cases nn : 0<n
    · have bpos : b ≤ n*b := by nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) (show 0≤b by omega)]
      linarith [mul_nonneg mm ha,hx.2]
    · have mp : 0 < m := by
        by_contra! h
        have zero : m=0 := by omega
        rw [zero,zero_mul,zero_add] at ex
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) (show 0≤b by omega),hx.1]
      have up : u ≤ m*u := by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0≤u by omega)]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) hv,hy.2]
  · have nn : 0<n := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge mm)) ha,
        mul_nonpos_of_nonpos_of_nonneg h (show 0≤b by omega),hx.1]
    have up : m*u≤ -u := by nlinarith [mul_nonneg (show 0≤ -m-1 by omega) (show 0≤u by omega)]
    linarith [mul_nonneg nn.le hv,hy.1]

end PowerfulLattice
