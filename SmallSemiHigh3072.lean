import SemiTile0x3072
import SemiTile512x3072
import SemiTile1024x3072
import SemiTile1536x3072
import SemiTile2048x3072
import SemiTile2560x3072
import SemiTile3072x3072
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high3072 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 3072≤d) (dhi : d<3584) : Excludes (a*d) (a*d) := by
  by_cases a0 : a<512
  · exact tile0x3072 ap am dp dm lt large shape (by omega) a0 dlo dhi
  by_cases a512 : a<1024
  · exact tile512x3072 ap am dp dm lt large shape (by omega) a512 dlo dhi
  by_cases a1024 : a<1536
  · exact tile1024x3072 ap am dp dm lt large shape (by omega) a1024 dlo dhi
  by_cases a1536 : a<2048
  · exact tile1536x3072 ap am dp dm lt large shape (by omega) a1536 dlo dhi
  by_cases a2048 : a<2560
  · exact tile2048x3072 ap am dp dm lt large shape (by omega) a2048 dlo dhi
  by_cases a2560 : a<3072
  · exact tile2560x3072 ap am dp dm lt large shape (by omega) a2560 dlo dhi
  exact tile3072x3072 ap am dp dm lt large shape (by omega) (by omega) dlo dhi
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
