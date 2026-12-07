import TightBand1097x138
import TightBand1097x150
import TightBand1097x162
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1097 {a d : ℕ} (ac : a<1097) (cd : 1097<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1097*d<1520417) (big : 4578170<a*1097*d) (mod : (a*1097*d)%16=1) : Excludes (a*1097*d) (a*1097*d) := by
  have low : 1105≤d := by
    omega
  by_cases h138 : d<1201
  · exact rule1097x138 ac ap am dp dm (by omega) h138 big mod
  by_cases h150 : d<1297
  · exact rule1097x150 ac ap am dp dm (by omega) h150 big mod
  exact rule1097x162 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
