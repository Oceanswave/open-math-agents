import TightBand1193x150
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule1193 {a d : ℕ} (ac : a<1193) (cd : 1193<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 1193*d<1520417) (big : 4578170<a*1193*d) (mod : (a*1193*d)%16=1) : Excludes (a*1193*d) (a*1193*d) := by
  have low : 1201≤d := by
    omega
  exact rule1193x150 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
