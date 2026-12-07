import SemiTile0x4096
import SemiTile512x4096
import SemiTile1024x4096
import SemiTile1536x4096
import SemiTile2048x4096
import SemiTile2560x4096
import SemiTile3072x4096
import SemiTile3584x4096
import SemiTile4096x4096
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxHeartbeats 1500000 in
theorem high4096 {a d : ℕ} (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lt : a<d) (large : 1520417≤a*d) (shape : (a*d)%16=1)  (dlo : 4096≤d) (dhi : d<4608) : Excludes (a*d) (a*d) := by
  by_cases a0 : a<512
  · exact tile0x4096 ap am dp dm lt large shape (by omega) a0 dlo dhi
  by_cases a512 : a<1024
  · exact tile512x4096 ap am dp dm lt large shape (by omega) a512 dlo dhi
  by_cases a1024 : a<1536
  · exact tile1024x4096 ap am dp dm lt large shape (by omega) a1024 dlo dhi
  by_cases a1536 : a<2048
  · exact tile1536x4096 ap am dp dm lt large shape (by omega) a1536 dlo dhi
  by_cases a2048 : a<2560
  · exact tile2048x4096 ap am dp dm lt large shape (by omega) a2048 dlo dhi
  by_cases a2560 : a<3072
  · exact tile2560x4096 ap am dp dm lt large shape (by omega) a2560 dlo dhi
  by_cases a3072 : a<3584
  · exact tile3072x4096 ap am dp dm lt large shape (by omega) a3072 dlo dhi
  by_cases a3584 : a<4096
  · exact tile3584x4096 ap am dp dm lt large shape (by omega) a3584 dlo dhi
  exact tile4096x4096 ap am dp dm lt large shape (by omega) (by omega) dlo dhi
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
