import TightBand593x75
import TightBand593x97
import TightBand593x119
import TightBand593x141
import TightBand593x163
import TightBand593x185
import TightBand593x207
import TightBand593x229
import TightBand593x251
import TightBand593x273
import TightBand593x295
import TightBand593x317
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule593 {a d : ℕ} (ac : a<593) (cd : 593<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 593*d<1520417) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  have low : 601≤d := by
    omega
  by_cases h75 : d<777
  · exact rule593x75 ac ap am dp dm (by omega) h75 big mod
  by_cases h97 : d<953
  · exact rule593x97 ac ap am dp dm (by omega) h97 big mod
  by_cases h119 : d<1129
  · exact rule593x119 ac ap am dp dm (by omega) h119 big mod
  by_cases h141 : d<1305
  · exact rule593x141 ac ap am dp dm (by omega) h141 big mod
  by_cases h163 : d<1481
  · exact rule593x163 ac ap am dp dm (by omega) h163 big mod
  by_cases h185 : d<1657
  · exact rule593x185 ac ap am dp dm (by omega) h185 big mod
  by_cases h207 : d<1833
  · exact rule593x207 ac ap am dp dm (by omega) h207 big mod
  by_cases h229 : d<2009
  · exact rule593x229 ac ap am dp dm (by omega) h229 big mod
  by_cases h251 : d<2185
  · exact rule593x251 ac ap am dp dm (by omega) h251 big mod
  by_cases h273 : d<2361
  · exact rule593x273 ac ap am dp dm (by omega) h273 big mod
  by_cases h295 : d<2537
  · exact rule593x295 ac ap am dp dm (by omega) h295 big mod
  exact rule593x317 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
