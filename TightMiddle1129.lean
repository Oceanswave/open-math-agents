import TightBand1129x142
import TightBand1129x154
import TightBand1129x166
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1129 {a d : ℕ} (ac : a<1129) (cd : 1129<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1129*d<1520417) (big : 4578170<a*1129*d) (mod : (a*1129*d)%16=1) : Excludes (a*1129*d) (a*1129*d) := by
  have low : 1137≤d := by
    omega
  by_cases h142 : d<1233
  · exact rule1129x142 ac ap am dp dm (by omega) h142 big mod
  by_cases h154 : d<1329
  · exact rule1129x154 ac ap am dp dm (by omega) h154 big mod
  exact rule1129x166 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
