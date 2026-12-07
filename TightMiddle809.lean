import TightBand809x102
import TightBand809x119
import TightBand809x136
import TightBand809x153
import TightBand809x170
import TightBand809x187
import TightBand809x204
import TightBand809x221
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule809 {a d : ℕ} (ac : a<809) (cd : 809<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 809*d<1520417) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  have low : 817≤d := by
    omega
  by_cases h102 : d<953
  · exact rule809x102 ac ap am dp dm (by omega) h102 big mod
  by_cases h119 : d<1089
  · exact rule809x119 ac ap am dp dm (by omega) h119 big mod
  by_cases h136 : d<1225
  · exact rule809x136 ac ap am dp dm (by omega) h136 big mod
  by_cases h153 : d<1361
  · exact rule809x153 ac ap am dp dm (by omega) h153 big mod
  by_cases h170 : d<1497
  · exact rule809x170 ac ap am dp dm (by omega) h170 big mod
  by_cases h187 : d<1633
  · exact rule809x187 ac ap am dp dm (by omega) h187 big mod
  by_cases h204 : d<1769
  · exact rule809x204 ac ap am dp dm (by omega) h204 big mod
  exact rule809x221 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
