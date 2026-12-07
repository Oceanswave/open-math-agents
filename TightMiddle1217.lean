import TightBand1217x153
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1217 {a d : ℕ} (ac : a<1217) (cd : 1217<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1217*d<1520417) (big : 4578170<a*1217*d) (mod : (a*1217*d)%16=1) : Excludes (a*1217*d) (a*1217*d) := by
  have low : 1225≤d := by
    omega
  exact rule1217x153 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
