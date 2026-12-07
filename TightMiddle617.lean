import TightBand617x78
import TightBand617x98
import TightBand617x118
import TightBand617x138
import TightBand617x158
import TightBand617x178
import TightBand617x198
import TightBand617x218
import TightBand617x238
import TightBand617x258
import TightBand617x278
import TightBand617x298
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule617 {a d : ℕ} (ac : a<617) (cd : 617<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 617*d<1520417) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  have low : 625≤d := by
    omega
  by_cases h78 : d<785
  · exact rule617x78 ac ap am dp dm (by omega) h78 big mod
  by_cases h98 : d<945
  · exact rule617x98 ac ap am dp dm (by omega) h98 big mod
  by_cases h118 : d<1105
  · exact rule617x118 ac ap am dp dm (by omega) h118 big mod
  by_cases h138 : d<1265
  · exact rule617x138 ac ap am dp dm (by omega) h138 big mod
  by_cases h158 : d<1425
  · exact rule617x158 ac ap am dp dm (by omega) h158 big mod
  by_cases h178 : d<1585
  · exact rule617x178 ac ap am dp dm (by omega) h178 big mod
  by_cases h198 : d<1745
  · exact rule617x198 ac ap am dp dm (by omega) h198 big mod
  by_cases h218 : d<1905
  · exact rule617x218 ac ap am dp dm (by omega) h218 big mod
  by_cases h238 : d<2065
  · exact rule617x238 ac ap am dp dm (by omega) h238 big mod
  by_cases h258 : d<2225
  · exact rule617x258 ac ap am dp dm (by omega) h258 big mod
  by_cases h278 : d<2385
  · exact rule617x278 ac ap am dp dm (by omega) h278 big mod
  exact rule617x298 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
