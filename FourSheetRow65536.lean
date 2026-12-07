import FourSheetGroup65536x0n4
import FourSheetGroup65536x8192n4
import FourSheetGroup65536x16384n4
import FourSheetGroup65536x24576n1
namespace PowerfulEuclid.PrimeFactorBound.ShortPairs
open PowerfulEuclid.Three PowerfulEuclid.PrimeFactorBound.SmallSemiprime
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fourSheetRow65536 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1633220252) (dl:65536≤d) (dr:d<66560) : Excludes (a*d) (a*d):=by
  have hi : a<26624:=by
    by_contra! huge
    have z:=Nat.mul_le_mul huge dl
    omega
  by_cases h0:a<2048
  · exact fourRun0x65536 ap am dp dm lt big shape cap (by omega) h0 dl dr
  by_cases h2048:a<4096
  · exact fourRun2048x65536 ap am dp dm lt big shape cap (by omega) h2048 dl dr
  by_cases h4096:a<6144
  · exact fourRun4096x65536 ap am dp dm lt big shape cap (by omega) h4096 dl dr
  by_cases h6144:a<8192
  · exact fourRun6144x65536 ap am dp dm lt big shape cap (by omega) h6144 dl dr
  by_cases h8192:a<10240
  · exact fourRun8192x65536 ap am dp dm lt big shape cap (by omega) h8192 dl dr
  by_cases h10240:a<12288
  · exact fourRun10240x65536 ap am dp dm lt big shape cap (by omega) h10240 dl dr
  by_cases h12288:a<14336
  · exact fourRun12288x65536 ap am dp dm lt big shape cap (by omega) h12288 dl dr
  by_cases h14336:a<16384
  · exact fourRun14336x65536 ap am dp dm lt big shape cap (by omega) h14336 dl dr
  by_cases h16384:a<18432
  · exact fourRun16384x65536 ap am dp dm lt big shape cap (by omega) h16384 dl dr
  by_cases h18432:a<20480
  · exact fourRun18432x65536 ap am dp dm lt big shape cap (by omega) h18432 dl dr
  by_cases h20480:a<22528
  · exact fourRun20480x65536 ap am dp dm lt big shape cap (by omega) h20480 dl dr
  by_cases h22528:a<24576
  · exact fourRun22528x65536 ap am dp dm lt big shape cap (by omega) h22528 dl dr
  exact fourRun24576x65536 ap am dp dm lt big shape cap (by omega) hi dl dr
end PowerfulEuclid.PrimeFactorBound.ShortPairs
