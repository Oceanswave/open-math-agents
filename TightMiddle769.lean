import TightBand769x97
import TightBand769x114
import TightBand769x131
import TightBand769x148
import TightBand769x165
import TightBand769x182
import TightBand769x199
import TightBand769x216
import TightBand769x233
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule769 {a d : ℕ} (ac : a<769) (cd : 769<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 769*d<1520417) (big : 4578170<a*769*d) (mod : (a*769*d)%16=1) : Excludes (a*769*d) (a*769*d) := by
  have low : 777≤d := by
    omega
  by_cases h97 : d<913
  · exact rule769x97 ac ap am dp dm (by omega) h97 big mod
  by_cases h114 : d<1049
  · exact rule769x114 ac ap am dp dm (by omega) h114 big mod
  by_cases h131 : d<1185
  · exact rule769x131 ac ap am dp dm (by omega) h131 big mod
  by_cases h148 : d<1321
  · exact rule769x148 ac ap am dp dm (by omega) h148 big mod
  by_cases h165 : d<1457
  · exact rule769x165 ac ap am dp dm (by omega) h165 big mod
  by_cases h182 : d<1593
  · exact rule769x182 ac ap am dp dm (by omega) h182 big mod
  by_cases h199 : d<1729
  · exact rule769x199 ac ap am dp dm (by omega) h199 big mod
  by_cases h216 : d<1865
  · exact rule769x216 ac ap am dp dm (by omega) h216 big mod
  exact rule769x233 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
