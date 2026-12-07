import SemiTile512x1024
import SemiTile1024x1024
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high1024 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 1024≤d) (dhi : d<1536) : Excludes (a*d) (a*d) := by
  have amin : 512≤a:=by
    by_contra! low
    have bound:=Nat.mul_le_mul (show a≤511 by omega) (show d≤1535 by omega)
    omega
  by_cases a512 : a<1024
  · exact tile512x1024 ap am dp dm lt large shape (by omega) a512 dlo dhi
  exact tile1024x1024 ap am dp dm lt large shape (by omega) (by omega) dlo dhi
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
