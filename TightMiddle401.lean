import TightBand401x51
import TightBand401x85
import TightBand401x119
import TightBand401x153
import TightBand401x187
import TightBand401x221
import TightBand401x255
import TightBand401x289
import TightBand401x323
import TightBand401x357
import TightBand401x391
import TightBand401x425
import TightBand401x459
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule401 {a d : ℕ} (ac : a<401) (cd : 401<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 401*d<1520417) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  have low : 409≤d := by
    omega
  by_cases h51 : d<681
  · exact rule401x51 ac ap am dp dm (by omega) h51 big mod
  by_cases h85 : d<953
  · exact rule401x85 ac ap am dp dm (by omega) h85 big mod
  by_cases h119 : d<1225
  · exact rule401x119 ac ap am dp dm (by omega) h119 big mod
  by_cases h153 : d<1497
  · exact rule401x153 ac ap am dp dm (by omega) h153 big mod
  by_cases h187 : d<1769
  · exact rule401x187 ac ap am dp dm (by omega) h187 big mod
  by_cases h221 : d<2041
  · exact rule401x221 ac ap am dp dm (by omega) h221 big mod
  by_cases h255 : d<2313
  · exact rule401x255 ac ap am dp dm (by omega) h255 big mod
  by_cases h289 : d<2585
  · exact rule401x289 ac ap am dp dm (by omega) h289 big mod
  by_cases h323 : d<2857
  · exact rule401x323 ac ap am dp dm (by omega) h323 big mod
  by_cases h357 : d<3129
  · exact rule401x357 ac ap am dp dm (by omega) h357 big mod
  by_cases h391 : d<3401
  · exact rule401x391 ac ap am dp dm (by omega) h391 big mod
  by_cases h425 : d<3673
  · exact rule401x425 ac ap am dp dm (by omega) h425 big mod
  exact rule401x459 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
