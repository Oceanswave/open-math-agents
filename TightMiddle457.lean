import TightBand457x58
import TightBand457x84
import TightBand457x110
import TightBand457x136
import TightBand457x162
import TightBand457x188
import TightBand457x214
import TightBand457x240
import TightBand457x266
import TightBand457x292
import TightBand457x318
import TightBand457x344
import TightBand457x370
import TightBand457x396
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule457 {a d : ℕ} (ac : a<457) (cd : 457<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 457*d<1520417) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  have low : 465≤d := by
    omega
  by_cases h58 : d<673
  · exact rule457x58 ac ap am dp dm (by omega) h58 big mod
  by_cases h84 : d<881
  · exact rule457x84 ac ap am dp dm (by omega) h84 big mod
  by_cases h110 : d<1089
  · exact rule457x110 ac ap am dp dm (by omega) h110 big mod
  by_cases h136 : d<1297
  · exact rule457x136 ac ap am dp dm (by omega) h136 big mod
  by_cases h162 : d<1505
  · exact rule457x162 ac ap am dp dm (by omega) h162 big mod
  by_cases h188 : d<1713
  · exact rule457x188 ac ap am dp dm (by omega) h188 big mod
  by_cases h214 : d<1921
  · exact rule457x214 ac ap am dp dm (by omega) h214 big mod
  by_cases h240 : d<2129
  · exact rule457x240 ac ap am dp dm (by omega) h240 big mod
  by_cases h266 : d<2337
  · exact rule457x266 ac ap am dp dm (by omega) h266 big mod
  by_cases h292 : d<2545
  · exact rule457x292 ac ap am dp dm (by omega) h292 big mod
  by_cases h318 : d<2753
  · exact rule457x318 ac ap am dp dm (by omega) h318 big mod
  by_cases h344 : d<2961
  · exact rule457x344 ac ap am dp dm (by omega) h344 big mod
  by_cases h370 : d<3169
  · exact rule457x370 ac ap am dp dm (by omega) h370 big mod
  exact rule457x396 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
