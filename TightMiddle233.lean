import TightBand233x30
import TightBand233x158
import TightBand233x286
import TightBand233x414
import TightBand233x542
import TightBand233x670
import TightBand233x798
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule233 {a d : ℕ} (ac : a<233) (cd : 233<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 233*d<1520417) (big : 4578170<a*233*d) (mod : (a*233*d)%16=1) : Excludes (a*233*d) (a*233*d) := by
  have low : 241≤d := by
    omega
  by_cases h30 : d<1265
  · exact rule233x30 ac ap am dp dm (by omega) h30 big mod
  by_cases h158 : d<2289
  · exact rule233x158 ac ap am dp dm (by omega) h158 big mod
  by_cases h286 : d<3313
  · exact rule233x286 ac ap am dp dm (by omega) h286 big mod
  by_cases h414 : d<4337
  · exact rule233x414 ac ap am dp dm (by omega) h414 big mod
  by_cases h542 : d<5361
  · exact rule233x542 ac ap am dp dm (by omega) h542 big mod
  by_cases h670 : d<6385
  · exact rule233x670 ac ap am dp dm (by omega) h670 big mod
  exact rule233x798 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
