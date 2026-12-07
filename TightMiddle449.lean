import TightBand449x57
import TightBand449x85
import TightBand449x113
import TightBand449x141
import TightBand449x169
import TightBand449x197
import TightBand449x225
import TightBand449x253
import TightBand449x281
import TightBand449x309
import TightBand449x337
import TightBand449x365
import TightBand449x393
import TightBand449x421
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule449 {a d : ℕ} (ac : a<449) (cd : 449<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 449*d<1520417) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  have low : 457≤d := by
    omega
  by_cases h57 : d<681
  · exact rule449x57 ac ap am dp dm (by omega) h57 big mod
  by_cases h85 : d<905
  · exact rule449x85 ac ap am dp dm (by omega) h85 big mod
  by_cases h113 : d<1129
  · exact rule449x113 ac ap am dp dm (by omega) h113 big mod
  by_cases h141 : d<1353
  · exact rule449x141 ac ap am dp dm (by omega) h141 big mod
  by_cases h169 : d<1577
  · exact rule449x169 ac ap am dp dm (by omega) h169 big mod
  by_cases h197 : d<1801
  · exact rule449x197 ac ap am dp dm (by omega) h197 big mod
  by_cases h225 : d<2025
  · exact rule449x225 ac ap am dp dm (by omega) h225 big mod
  by_cases h253 : d<2249
  · exact rule449x253 ac ap am dp dm (by omega) h253 big mod
  by_cases h281 : d<2473
  · exact rule449x281 ac ap am dp dm (by omega) h281 big mod
  by_cases h309 : d<2697
  · exact rule449x309 ac ap am dp dm (by omega) h309 big mod
  by_cases h337 : d<2921
  · exact rule449x337 ac ap am dp dm (by omega) h337 big mod
  by_cases h365 : d<3145
  · exact rule449x365 ac ap am dp dm (by omega) h365 big mod
  by_cases h393 : d<3369
  · exact rule449x393 ac ap am dp dm (by omega) h393 big mod
  exact rule449x421 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
