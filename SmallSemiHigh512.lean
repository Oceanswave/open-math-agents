import RootWindow512
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high512 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 512≤d) (dhi : d<1024) : Excludes (a*d) (a*d) := by
  have bound:=Nat.mul_le_mul (show a≤1023 by omega) (show d≤1023 by omega)
  omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
