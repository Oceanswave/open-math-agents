import TightBand1201x151
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1201 {a d : ℕ} (ac : a<1201) (cd : 1201<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1201*d<1520417) (big : 4578170<a*1201*d) (mod : (a*1201*d)%16=1) : Excludes (a*1201*d) (a*1201*d) := by
  have low : 1209≤d := by
    omega
  exact rule1201x151 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
