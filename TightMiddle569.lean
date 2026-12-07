import TightBand569x72
import TightBand569x96
import TightBand569x120
import TightBand569x144
import TightBand569x168
import TightBand569x192
import TightBand569x216
import TightBand569x240
import TightBand569x264
import TightBand569x288
import TightBand569x312
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule569 {a d : ℕ} (ac : a<569) (cd : 569<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 569*d<1520417) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  have low : 577≤d := by
    omega
  by_cases h72 : d<769
  · exact rule569x72 ac ap am dp dm (by omega) h72 big mod
  by_cases h96 : d<961
  · exact rule569x96 ac ap am dp dm (by omega) h96 big mod
  by_cases h120 : d<1153
  · exact rule569x120 ac ap am dp dm (by omega) h120 big mod
  by_cases h144 : d<1345
  · exact rule569x144 ac ap am dp dm (by omega) h144 big mod
  by_cases h168 : d<1537
  · exact rule569x168 ac ap am dp dm (by omega) h168 big mod
  by_cases h192 : d<1729
  · exact rule569x192 ac ap am dp dm (by omega) h192 big mod
  by_cases h216 : d<1921
  · exact rule569x216 ac ap am dp dm (by omega) h216 big mod
  by_cases h240 : d<2113
  · exact rule569x240 ac ap am dp dm (by omega) h240 big mod
  by_cases h264 : d<2305
  · exact rule569x264 ac ap am dp dm (by omega) h264 big mod
  by_cases h288 : d<2497
  · exact rule569x288 ac ap am dp dm (by omega) h288 big mod
  exact rule569x312 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
