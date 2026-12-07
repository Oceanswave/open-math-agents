import TightBand601x76
import TightBand601x97
import TightBand601x118
import TightBand601x139
import TightBand601x160
import TightBand601x181
import TightBand601x202
import TightBand601x223
import TightBand601x244
import TightBand601x265
import TightBand601x286
import TightBand601x307
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule601 {a d : ℕ} (ac : a<601) (cd : 601<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 601*d<1520417) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  have low : 609≤d := by
    omega
  by_cases h76 : d<777
  · exact rule601x76 ac ap am dp dm (by omega) h76 big mod
  by_cases h97 : d<945
  · exact rule601x97 ac ap am dp dm (by omega) h97 big mod
  by_cases h118 : d<1113
  · exact rule601x118 ac ap am dp dm (by omega) h118 big mod
  by_cases h139 : d<1281
  · exact rule601x139 ac ap am dp dm (by omega) h139 big mod
  by_cases h160 : d<1449
  · exact rule601x160 ac ap am dp dm (by omega) h160 big mod
  by_cases h181 : d<1617
  · exact rule601x181 ac ap am dp dm (by omega) h181 big mod
  by_cases h202 : d<1785
  · exact rule601x202 ac ap am dp dm (by omega) h202 big mod
  by_cases h223 : d<1953
  · exact rule601x223 ac ap am dp dm (by omega) h223 big mod
  by_cases h244 : d<2121
  · exact rule601x244 ac ap am dp dm (by omega) h244 big mod
  by_cases h265 : d<2289
  · exact rule601x265 ac ap am dp dm (by omega) h265 big mod
  by_cases h286 : d<2457
  · exact rule601x286 ac ap am dp dm (by omega) h286 big mod
  exact rule601x307 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
