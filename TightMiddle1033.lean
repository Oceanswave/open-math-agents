import TightBand1033x130
import TightBand1033x143
import TightBand1033x156
import TightBand1033x169
import TightBand1033x182
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1033 {a d : ℕ} (ac : a<1033) (cd : 1033<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1033*d<1520417) (big : 4578170<a*1033*d) (mod : (a*1033*d)%16=1) : Excludes (a*1033*d) (a*1033*d) := by
  have low : 1041≤d := by
    omega
  by_cases h130 : d<1145
  · exact rule1033x130 ac ap am dp dm (by omega) h130 big mod
  by_cases h143 : d<1249
  · exact rule1033x143 ac ap am dp dm (by omega) h143 big mod
  by_cases h156 : d<1353
  · exact rule1033x156 ac ap am dp dm (by omega) h156 big mod
  by_cases h169 : d<1457
  · exact rule1033x169 ac ap am dp dm (by omega) h169 big mod
  exact rule1033x182 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
