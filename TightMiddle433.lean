import TightBand433x55
import TightBand433x85
import TightBand433x115
import TightBand433x145
import TightBand433x175
import TightBand433x205
import TightBand433x235
import TightBand433x265
import TightBand433x295
import TightBand433x325
import TightBand433x355
import TightBand433x385
import TightBand433x415
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule433 {a d : ℕ} (ac : a<433) (cd : 433<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 433*d<1520417) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  have low : 441≤d := by
    omega
  by_cases h55 : d<681
  · exact rule433x55 ac ap am dp dm (by omega) h55 big mod
  by_cases h85 : d<921
  · exact rule433x85 ac ap am dp dm (by omega) h85 big mod
  by_cases h115 : d<1161
  · exact rule433x115 ac ap am dp dm (by omega) h115 big mod
  by_cases h145 : d<1401
  · exact rule433x145 ac ap am dp dm (by omega) h145 big mod
  by_cases h175 : d<1641
  · exact rule433x175 ac ap am dp dm (by omega) h175 big mod
  by_cases h205 : d<1881
  · exact rule433x205 ac ap am dp dm (by omega) h205 big mod
  by_cases h235 : d<2121
  · exact rule433x235 ac ap am dp dm (by omega) h235 big mod
  by_cases h265 : d<2361
  · exact rule433x265 ac ap am dp dm (by omega) h265 big mod
  by_cases h295 : d<2601
  · exact rule433x295 ac ap am dp dm (by omega) h295 big mod
  by_cases h325 : d<2841
  · exact rule433x325 ac ap am dp dm (by omega) h325 big mod
  by_cases h355 : d<3081
  · exact rule433x355 ac ap am dp dm (by omega) h355 big mod
  by_cases h385 : d<3321
  · exact rule433x385 ac ap am dp dm (by omega) h385 big mod
  exact rule433x415 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
