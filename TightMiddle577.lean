import TightBand577x73
import TightBand577x96
import TightBand577x119
import TightBand577x142
import TightBand577x165
import TightBand577x188
import TightBand577x211
import TightBand577x234
import TightBand577x257
import TightBand577x280
import TightBand577x303
import TightBand577x326
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule577 {a d : ℕ} (ac : a<577) (cd : 577<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 577*d<1520417) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  have low : 585≤d := by
    omega
  by_cases h73 : d<769
  · exact rule577x73 ac ap am dp dm (by omega) h73 big mod
  by_cases h96 : d<953
  · exact rule577x96 ac ap am dp dm (by omega) h96 big mod
  by_cases h119 : d<1137
  · exact rule577x119 ac ap am dp dm (by omega) h119 big mod
  by_cases h142 : d<1321
  · exact rule577x142 ac ap am dp dm (by omega) h142 big mod
  by_cases h165 : d<1505
  · exact rule577x165 ac ap am dp dm (by omega) h165 big mod
  by_cases h188 : d<1689
  · exact rule577x188 ac ap am dp dm (by omega) h188 big mod
  by_cases h211 : d<1873
  · exact rule577x211 ac ap am dp dm (by omega) h211 big mod
  by_cases h234 : d<2057
  · exact rule577x234 ac ap am dp dm (by omega) h234 big mod
  by_cases h257 : d<2241
  · exact rule577x257 ac ap am dp dm (by omega) h257 big mod
  by_cases h280 : d<2425
  · exact rule577x280 ac ap am dp dm (by omega) h280 big mod
  by_cases h303 : d<2609
  · exact rule577x303 ac ap am dp dm (by omega) h303 big mod
  exact rule577x326 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
