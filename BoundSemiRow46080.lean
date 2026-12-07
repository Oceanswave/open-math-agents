import BoundSemiGroup46080x0
import BoundSemiGroup46080x5
import BoundSemiGroup46080x10
import BoundSemiGroup46080x15
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row46080 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1722735440) (dl:46080≤d) (dr:d<47104) : Excludes (a*d) (a*d):=by
  have upper : a<38912:=by
    by_contra! high
    have bad:=Nat.mul_le_mul high dl
    omega
  by_cases h0 : a<2048
  · exact strip0x46080 ap am dp dm lt big shape (by omega) h0 dl dr
  by_cases h2048 : a<4096
  · exact strip2048x46080 ap am dp dm lt big shape (by omega) h2048 dl dr
  by_cases h4096 : a<6144
  · exact strip4096x46080 ap am dp dm lt big shape (by omega) h4096 dl dr
  by_cases h6144 : a<8192
  · exact strip6144x46080 ap am dp dm lt big shape (by omega) h6144 dl dr
  by_cases h8192 : a<10240
  · exact strip8192x46080 ap am dp dm lt big shape (by omega) h8192 dl dr
  by_cases h10240 : a<12288
  · exact strip10240x46080 ap am dp dm lt big shape (by omega) h10240 dl dr
  by_cases h12288 : a<14336
  · exact strip12288x46080 ap am dp dm lt big shape (by omega) h12288 dl dr
  by_cases h14336 : a<16384
  · exact strip14336x46080 ap am dp dm lt big shape (by omega) h14336 dl dr
  by_cases h16384 : a<18432
  · exact strip16384x46080 ap am dp dm lt big shape (by omega) h16384 dl dr
  by_cases h18432 : a<20480
  · exact strip18432x46080 ap am dp dm lt big shape (by omega) h18432 dl dr
  by_cases h20480 : a<22528
  · exact strip20480x46080 ap am dp dm lt big shape (by omega) h20480 dl dr
  by_cases h22528 : a<24576
  · exact strip22528x46080 ap am dp dm lt big shape (by omega) h22528 dl dr
  by_cases h24576 : a<26624
  · exact strip24576x46080 ap am dp dm lt big shape (by omega) h24576 dl dr
  by_cases h26624 : a<28672
  · exact strip26624x46080 ap am dp dm lt big shape (by omega) h26624 dl dr
  by_cases h28672 : a<30720
  · exact strip28672x46080 ap am dp dm lt big shape (by omega) h28672 dl dr
  by_cases h30720 : a<32768
  · exact strip30720x46080 ap am dp dm lt big shape (by omega) h30720 dl dr
  by_cases h32768 : a<34816
  · exact strip32768x46080 ap am dp dm lt big shape (by omega) h32768 dl dr
  by_cases h34816 : a<36864
  · exact strip34816x46080 ap am dp dm lt big shape (by omega) h34816 dl dr
  exact strip36864x46080 ap am dp dm lt big shape (by omega) upper dl dr
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
