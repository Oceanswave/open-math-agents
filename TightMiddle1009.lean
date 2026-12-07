import TightBand1009x127
import TightBand1009x140
import TightBand1009x153
import TightBand1009x166
import TightBand1009x179
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1009 {a d : ℕ} (ac : a<1009) (cd : 1009<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1009*d<1520417) (big : 4578170<a*1009*d) (mod : (a*1009*d)%16=1) : Excludes (a*1009*d) (a*1009*d) := by
  have low : 1017≤d := by
    omega
  by_cases h127 : d<1121
  · exact rule1009x127 ac ap am dp dm (by omega) h127 big mod
  by_cases h140 : d<1225
  · exact rule1009x140 ac ap am dp dm (by omega) h140 big mod
  by_cases h153 : d<1329
  · exact rule1009x153 ac ap am dp dm (by omega) h153 big mod
  by_cases h166 : d<1433
  · exact rule1009x166 ac ap am dp dm (by omega) h166 big mod
  exact rule1009x179 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
