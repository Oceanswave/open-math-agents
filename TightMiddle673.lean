import TightBand673x85
import TightBand673x103
import TightBand673x121
import TightBand673x139
import TightBand673x157
import TightBand673x175
import TightBand673x193
import TightBand673x211
import TightBand673x229
import TightBand673x247
import TightBand673x265
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule673 {a d : ℕ} (ac : a<673) (cd : 673<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 673*d<1520417) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  have low : 681≤d := by
    omega
  by_cases h85 : d<825
  · exact rule673x85 ac ap am dp dm (by omega) h85 big mod
  by_cases h103 : d<969
  · exact rule673x103 ac ap am dp dm (by omega) h103 big mod
  by_cases h121 : d<1113
  · exact rule673x121 ac ap am dp dm (by omega) h121 big mod
  by_cases h139 : d<1257
  · exact rule673x139 ac ap am dp dm (by omega) h139 big mod
  by_cases h157 : d<1401
  · exact rule673x157 ac ap am dp dm (by omega) h157 big mod
  by_cases h175 : d<1545
  · exact rule673x175 ac ap am dp dm (by omega) h175 big mod
  by_cases h193 : d<1689
  · exact rule673x193 ac ap am dp dm (by omega) h193 big mod
  by_cases h211 : d<1833
  · exact rule673x211 ac ap am dp dm (by omega) h211 big mod
  by_cases h229 : d<1977
  · exact rule673x229 ac ap am dp dm (by omega) h229 big mod
  by_cases h247 : d<2121
  · exact rule673x247 ac ap am dp dm (by omega) h247 big mod
  exact rule673x265 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
