import TightBand241x31
import TightBand241x159
import TightBand241x287
import TightBand241x343
import TightBand241x399
import TightBand241x455
import TightBand241x511
import TightBand241x567
import TightBand241x623
import TightBand241x679
import TightBand241x735
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule241 {a d : ℕ} (ac : a<241) (cd : 241<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 241*d<1520417) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  have low : 249≤d := by
    omega
  by_cases h31 : d<1273
  · exact rule241x31 ac ap am dp dm (by omega) h31 big mod
  by_cases h159 : d<2297
  · exact rule241x159 ac ap am dp dm (by omega) h159 big mod
  by_cases h287 : d<2745
  · exact rule241x287 ac ap am dp dm (by omega) h287 big mod
  by_cases h343 : d<3193
  · exact rule241x343 ac ap am dp dm (by omega) h343 big mod
  by_cases h399 : d<3641
  · exact rule241x399 ac ap am dp dm (by omega) h399 big mod
  by_cases h455 : d<4089
  · exact rule241x455 ac ap am dp dm (by omega) h455 big mod
  by_cases h511 : d<4537
  · exact rule241x511 ac ap am dp dm (by omega) h511 big mod
  by_cases h567 : d<4985
  · exact rule241x567 ac ap am dp dm (by omega) h567 big mod
  by_cases h623 : d<5433
  · exact rule241x623 ac ap am dp dm (by omega) h623 big mod
  by_cases h679 : d<5881
  · exact rule241x679 ac ap am dp dm (by omega) h679 big mod
  exact rule241x735 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
