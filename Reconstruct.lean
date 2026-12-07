import Euclid
import Chinese

namespace PowerfulEuclid

/-- A canonical modulus slope and the terminal Euclidean basis cover every
positive primitive solution of bounded height. -/
theorem frame_for_point {M H t x y : ℕ} {f : Frame} (inv : Valid H M t f)
    (point : x ≡ t*y [MOD M]) :
    ∃ m n : ℤ, (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have con := Int.natCast_modEq_iff.mpr point.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp con
  push_cast at hk
  have pt : (x:ℤ)=(t*f.s)*(f.s*y)+M*k := by
    rcases inv.sign with h|h <;> simpa [h] using hk
  have nz : (M:ℤ)≠0 := by
    have pos := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) inv.above) inv.positive
    have det := inv.determinant
    exact_mod_cast (show M≠0 by omega)
  exact PowerfulLattice.basis_covers nz hi (by simpa [neg_mul] using hj) pt
    (by exact_mod_cast inv.determinant)

theorem large_point {M H t x y : ℕ} (large : H<M) (big : 2*H^2<M) (small : t<M)
    (point : x ≡ t*y [MOD M]) (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop H ⟨M,t,1,0,1⟩
    f.s=1 ∧ x=f.a ∧ y=f.u := by
  let f:=stop H ⟨M,t,1,0,1⟩
  have h : Valid H M t f ∧ f.a≤H := finite_basis large small
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have hz : -(H:ℤ)≤f.s*y ∧ f.s*y≤H := by
    rcases h.1.sign with s|s <;> rw [s] <;> simp only [one_mul,neg_one_mul] <;> omega
  have intcop : IsCoprime (x:ℤ) (f.s*y) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rcases h.1.sign with s|s <;> simpa [s] using cop
  have ⟨a,z⟩ := PowerfulLattice.only_candidate (M:=(M:ℤ)) (H:=(H:ℤ))
    (by exact_mod_cast big) (show (0:ℤ)≤f.a ∧ (f.a:ℤ)≤H by exact_mod_cast And.intro (Nat.zero_le _) h.2)
    (by exact_mod_cast h.1.above) (by exact_mod_cast h.1.positive) (Int.natCast_nonneg f.v)
    (by exact_mod_cast h.1.determinant) (by exact_mod_cast hx) hz cx cz intcop
  have plus : f.s=1 := h.1.sign.resolve_right (fun bad => by
    rw [bad,neg_one_mul] at z
    have := h.1.positive
    omega)
  rw [plus,one_mul] at z
  exact ⟨plus,by exact_mod_cast a,by exact_mod_cast z⟩

/-- It suffices to test the Euclidean candidate once per enumerated root. -/
theorem all_large {M H x y : ℕ} (large : H<M) (big : 2*H^2<M)
    {rs : List ℕ} (complete : PowerfulCRT.Covers M rs) (div : M∣x^4+y^4)
    (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    ∃ t∈rs, let f:=stop H ⟨M,t,1,0,1⟩; f.s=1 ∧ x=f.a ∧ y=f.u := by
  obtain ⟨t,lt,root,line⟩ := PowerfulLattice.fourth_root_slope
    (lt_of_le_of_lt (Nat.zero_le _) large) cop div
  have listed := complete t root
  rw [Nat.mod_eq_of_lt lt] at listed
  exact ⟨t,listed,large_point large big lt line cop hx hy⟩

end PowerfulEuclid
