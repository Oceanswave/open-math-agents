import FourSheetGroup168960x0n4
import FourSheetGroup168960x8192n1
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.PrimeFactorBound.SmallSemiprime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fourSheetRow168960 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1633220252) (dl:168960≤d) (dr:d<169984) : Excludes (a*d) (a*d):=by
  have hi : a<10240:=by
    by_contra! huge
    have z:=Nat.mul_le_mul huge dl
    omega
  by_cases h0:a<2048
  · exact fourRun0x168960 ap am dp dm lt big shape cap (by omega) h0 dl dr
  by_cases h2048:a<4096
  · exact fourRun2048x168960 ap am dp dm lt big shape cap (by omega) h2048 dl dr
  by_cases h4096:a<6144
  · exact fourRun4096x168960 ap am dp dm lt big shape cap (by omega) h4096 dl dr
  by_cases h6144:a<8192
  · exact fourRun6144x168960 ap am dp dm lt big shape cap (by omega) h6144 dl dr
  exact fourRun8192x168960 ap am dp dm lt big shape cap (by omega) hi dl dr
end PowerfulEuclid.PrimeFactorBound.ShortPairs
