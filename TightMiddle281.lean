import TightBand281x36
import TightBand281x82
import TightBand281x128
import TightBand281x174
import TightBand281x220
import TightBand281x266
import TightBand281x312
import TightBand281x358
import TightBand281x404
import TightBand281x450
import TightBand281x496
import TightBand281x542
import TightBand281x588
import TightBand281x634
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule281 {a d : ℕ} (ac : a<281) (cd : 281<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 281*d<1520417) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  have low : 289≤d := by
    omega
  by_cases h36 : d<657
  · exact rule281x36 ac ap am dp dm (by omega) h36 big mod
  by_cases h82 : d<1025
  · exact rule281x82 ac ap am dp dm (by omega) h82 big mod
  by_cases h128 : d<1393
  · exact rule281x128 ac ap am dp dm (by omega) h128 big mod
  by_cases h174 : d<1761
  · exact rule281x174 ac ap am dp dm (by omega) h174 big mod
  by_cases h220 : d<2129
  · exact rule281x220 ac ap am dp dm (by omega) h220 big mod
  by_cases h266 : d<2497
  · exact rule281x266 ac ap am dp dm (by omega) h266 big mod
  by_cases h312 : d<2865
  · exact rule281x312 ac ap am dp dm (by omega) h312 big mod
  by_cases h358 : d<3233
  · exact rule281x358 ac ap am dp dm (by omega) h358 big mod
  by_cases h404 : d<3601
  · exact rule281x404 ac ap am dp dm (by omega) h404 big mod
  by_cases h450 : d<3969
  · exact rule281x450 ac ap am dp dm (by omega) h450 big mod
  by_cases h496 : d<4337
  · exact rule281x496 ac ap am dp dm (by omega) h496 big mod
  by_cases h542 : d<4705
  · exact rule281x542 ac ap am dp dm (by omega) h542 big mod
  by_cases h588 : d<5073
  · exact rule281x588 ac ap am dp dm (by omega) h588 big mod
  exact rule281x634 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
