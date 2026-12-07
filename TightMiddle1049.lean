import TightBand1049x132
import TightBand1049x145
import TightBand1049x158
import TightBand1049x171
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1049 {a d : ℕ} (ac : a<1049) (cd : 1049<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1049*d<1520417) (big : 4578170<a*1049*d) (mod : (a*1049*d)%16=1) : Excludes (a*1049*d) (a*1049*d) := by
  have low : 1057≤d := by
    omega
  by_cases h132 : d<1161
  · exact rule1049x132 ac ap am dp dm (by omega) h132 big mod
  by_cases h145 : d<1265
  · exact rule1049x145 ac ap am dp dm (by omega) h145 big mod
  by_cases h158 : d<1369
  · exact rule1049x158 ac ap am dp dm (by omega) h158 big mod
  exact rule1049x171 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
