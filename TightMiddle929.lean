import TightBand929x117
import TightBand929x132
import TightBand929x147
import TightBand929x162
import TightBand929x177
import TightBand929x192
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule929 {a d : ℕ} (ac : a<929) (cd : 929<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 929*d<1520417) (big : 4578170<a*929*d) (mod : (a*929*d)%16=1) : Excludes (a*929*d) (a*929*d) := by
  have low : 937≤d := by
    omega
  by_cases h117 : d<1057
  · exact rule929x117 ac ap am dp dm (by omega) h117 big mod
  by_cases h132 : d<1177
  · exact rule929x132 ac ap am dp dm (by omega) h132 big mod
  by_cases h147 : d<1297
  · exact rule929x147 ac ap am dp dm (by omega) h147 big mod
  by_cases h162 : d<1417
  · exact rule929x162 ac ap am dp dm (by omega) h162 big mod
  by_cases h177 : d<1537
  · exact rule929x177 ac ap am dp dm (by omega) h177 big mod
  exact rule929x192 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
