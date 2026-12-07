import PrimeFactorBound
import Directions

namespace PowerfulEuclid.PrimeFactorBound.Direction
open PowerfulEuclid.Three.Directions

/-- One primitive vector represents all four quartic slopes, up to swapping
coordinates and a sign. The determinant bound removes the sign ambiguity. -/
theorem unique {p a c x y h : ℕ} (prime : p.Prime) (odd : p≠2)
    (ap : 0<a) (cp : 0<c) (xp : 0<x) (yp : 0<y)
    (ac : a.Coprime c) (xy : x.Coprime y) (short : h*(a+c)<p^3)
    (xh : x≤h) (yh : y≤h) (av : p^3∣a^4+c^4) (xv : p^3∣x^4+y^4) :
    (a=x ∧ c=y) ∨ (c=x ∧ a=y) := by
  have m : 0<p^3:=pow_pos prime.pos _
  obtain ⟨r,_,root,rl⟩:=PowerfulLattice.fourth_root_slope m ac av
  obtain ⟨t,_,troot,tl⟩:=PowerfulLattice.fourth_root_slope m xy xv
  have zero {u : ℕ} (dv : p^3∣u^4+1) : (u:ZMod (p^3))^4= -1 := by
    have z:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at z
    linear_combination z
  have rc : (a:ZMod (p^3))=r*c := by
    simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr rl
  have check {v w : ℕ}
      (eq : (v:ZMod (p^3))=t*w ∨ (v:ZMod (p^3))+t*w=0) :
      onLine (p^3) t v w=true := by
    apply decide_eq_true
    rcases eq with eq|eq
    · left
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul] using eq)
    · right
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_zero] using eq)
  have match_line {v w : ℕ} (vp : 0<v) (co : v.Coprime w) (small : h*(v+w)<p^3)
      (ok : onLine (p^3) t v w=true) : v=x ∧ w=y := by
    simpa only [co.gcd_eq_one,Nat.div_one] using
      normalized vp xp xy (collinear vp yp small xh yh tl ok)
  have rr:=zero root
  rcases PowerfulHensel.four_roots_prime_power prime odd (by decide) (zero troot) rr with e|e|e|e
  · exact Or.inl (match_line ap ac short (check (Or.inl (e ▸ rc))))
  · apply Or.inl (match_line ap ac short (check (Or.inr ?_)))
    rw [e,rc];ring
  · apply Or.inr (match_line cp ac.symm (by rwa [Nat.add_comm]) (check (Or.inr ?_)))
    rw [e,rc];linear_combination (c:ZMod (p^3))*rr
  · apply Or.inr (match_line cp ac.symm (by rwa [Nat.add_comm]) (check (Or.inl ?_)))
    rw [e,rc];linear_combination (c:ZMod (p^3))*rr

def clear (B p a c : ℕ) :=
  H<a || H<c || a=c || N≤a^4+c^4 ||
    !((List.range (B/p+1)).any (squareQuotient ((a^4+c^4)/p^3)))

theorem clear_sound {B p a c : ℕ} (pr : p.Prime) (odd : p≠2)
    (ap : 0<a) (cp : 0<c) (co : a.Coprime c) (short : H*(a+c)<p^3)
    (av : p^3∣a^4+c^4) (ok : clear B p a c=true) : Excludes B p := by
  intro b k x y bound dv xp xy yp cop eq under
  have xv : p^3∣x^4+y^4:=eq ▸ (pow_dvd_pow_of_dvd dv 3).trans (dvd_mul_right _ _)
  obtain ⟨q,bv⟩:=dv
  have qp : 0<q := by
    by_contra! bad
    have eq0 : q=0:=by omega
    simp [bv,eq0] at eq
    nlinarith [Nat.pow_pos xp (n:=4)]
  have vals : a^4+c^4=x^4+y^4 ∧ a≤H ∧ c≤H ∧ a≠c := by
    rcases unique pr odd ap cp xp (xp.trans xy) co cop short (xy.le.trans yp) yp av xv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,xy.le.trans yp,yp,xy.ne⟩
    · exact ⟨Nat.add_comm ..,yp,xy.le.trans yp,xy.ne'⟩
  obtain ⟨same,ah,ch,ne⟩:=vals
  have z : (a^4+c^4)/p^3=q^3*k^2 := by
    rw [same,eq,bv,mul_pow,Nat.mul_assoc,Nat.mul_div_cancel_left _ (pow_pos pr.pos _)]
  have qt : squareQuotient ((a^4+c^4)/p^3) q=true := by
    simp [squareQuotient,z,qp.ne',Nat.mul_div_cancel_left _ (pow_pos qp 3),Nat.sqrt_eq]
  have mem : q∈List.range (B/p+1) := by
    apply List.mem_range.mpr
    have h:= (Nat.le_div_iff_mul_le pr.pos).mpr (by simpa [Nat.mul_comm,bv] using bound : q*p≤B)
    omega
  have any_:=(List.any_eq_true).mpr ⟨q,mem,qt⟩
  simp [clear,ah.not_gt,ch.not_gt,ne,same ▸ under.not_ge,any_] at ok

end PowerfulEuclid.PrimeFactorBound.Direction

