import SemiTile512x2048
import SemiTile1024x2048
import SemiTile1536x2048
import SemiTile2048x2048
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high2048 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 2048≤d) (dhi : d<2560) : Excludes (a*d) (a*d) := by
  have amin : 512≤a:=by
    by_contra! low
    have bound:=Nat.mul_le_mul (show a≤511 by omega) (show d≤2559 by omega)
    omega
  by_cases a512 : a<1024
  · exact tile512x2048 ap am dp dm lt large shape (by omega) a512 dlo dhi
  by_cases a1024 : a<1536
  · exact tile1024x2048 ap am dp dm lt large shape (by omega) a1024 dlo dhi
  by_cases a1536 : a<2048
  · exact tile1536x2048 ap am dp dm lt large shape (by omega) a1536 dlo dhi
  exact tile2048x2048 ap am dp dm lt large shape (by omega) (by omega) dlo dhi
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
