import FourSheetGroup117760x0n4
import FourSheetGroup117760x8192n3
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.PrimeFactorBound.SmallSemiprime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fourSheetRow117760 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1633220252) (dl:117760≤d) (dr:d<118784) : Excludes (a*d) (a*d):=by
  have hi : a<14336:=by
    by_contra! huge
    have z:=Nat.mul_le_mul huge dl
    omega
  by_cases h0:a<2048
  · exact fourRun0x117760 ap am dp dm lt big shape cap (by omega) h0 dl dr
  by_cases h2048:a<4096
  · exact fourRun2048x117760 ap am dp dm lt big shape cap (by omega) h2048 dl dr
  by_cases h4096:a<6144
  · exact fourRun4096x117760 ap am dp dm lt big shape cap (by omega) h4096 dl dr
  by_cases h6144:a<8192
  · exact fourRun6144x117760 ap am dp dm lt big shape cap (by omega) h6144 dl dr
  by_cases h8192:a<10240
  · exact fourRun8192x117760 ap am dp dm lt big shape cap (by omega) h8192 dl dr
  by_cases h10240:a<12288
  · exact fourRun10240x117760 ap am dp dm lt big shape cap (by omega) h10240 dl dr
  exact fourRun12288x117760 ap am dp dm lt big shape cap (by omega) hi dl dr
end PowerfulEuclid.PrimeFactorBound.ShortPairs
