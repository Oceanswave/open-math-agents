import SiftReady
namespace PowerfulEuclid.Cube.Sieve
def fitsCube (q e : ℕ) := let v:=q/e^3
  decide (q%e^3=0 ∧ (Nat.sqrt v)^2=v)
def factorScan (q : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | i+1,z => if z≤1 then false else
    let p:=z.minFac
    fitsCube q p || factorScan q i (z/p)

private theorem match_square {e k : ℕ} (ep : 0<e) : fitsCube (e^3*k^2) e=true := by
  have nz : 0<e^3 := pow_pos ep _
  simp [fitsCube,Nat.mul_div_cancel_left _ nz]
theorem scan_sound {e k q : ℕ} (pr : e.Prime) (eq : q=e^3*k^2) (i z : ℕ)
    (dvd : e∣z) (pos : 0<z) (lim : z<2^i) : factorScan q i z=true := by
  induction i generalizing z with
  | zero => norm_num at lim;omega
  | succ i ih =>
    have ep := pr.two_le
    have bound:=Nat.le_of_dvd pos dvd
    have nz : ¬z≤1 := by omega
    rw [factorScan,if_neg nz,Bool.or_eq_true]
    by_cases same : z.minFac=e
    · exact Or.inl (same ▸ eq ▸ match_square pr.pos)
    · apply Or.inr
      have small:=Nat.minFac_prime (show z≠1 by omega)
      have p2:=small.two_le
      have pd:=Nat.minFac_dvd z
      have rep:=Nat.div_mul_cancel pd
      have prod : e∣(z/z.minFac)*z.minFac := by simpa only [rep] using dvd
      have rest : e∣z/z.minFac := (pr.dvd_mul.mp prod).resolve_right (fun h => same ((Nat.prime_dvd_prime_iff_eq pr small).mp h).symm)
      apply ih _ rest
      · exact Nat.div_pos (Nat.le_of_dvd pos pd) small.pos
      · apply (Nat.div_lt_iff_lt_mul small.pos).mpr
        rw [pow_succ] at lim
        exact lim.trans_le (Nat.mul_le_mul_left _ p2)

theorem guard_le {P q : ℕ} (qp : 0<q) : guard P q ≤ q := by
  have gp:=Nat.gcd_pos_of_pos_left P qp
  simp only [guard]
  split
  next => omega
  next =>
    exact (Nat.gcd_le_right _ gp).trans (Nat.gcd_le_left _ qp)
end PowerfulEuclid.Cube.Sieve
