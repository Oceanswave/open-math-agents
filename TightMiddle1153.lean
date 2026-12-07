import TightBand1153x145
import TightBand1153x157
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1153 {a d : ℕ} (ac : a<1153) (cd : 1153<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1153*d<1520417) (big : 4578170<a*1153*d) (mod : (a*1153*d)%16=1) : Excludes (a*1153*d) (a*1153*d) := by
  have low : 1161≤d := by
    omega
  by_cases h145 : d<1257
  · exact rule1153x145 ac ap am dp dm (by omega) h145 big mod
  exact rule1153x157 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
