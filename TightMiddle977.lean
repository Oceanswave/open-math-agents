import TightBand977x123
import TightBand977x137
import TightBand977x151
import TightBand977x165
import TightBand977x179
import TightBand977x193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule977 {a d : ℕ} (ac : a<977) (cd : 977<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 977*d<1520417) (big : 4578170<a*977*d) (mod : (a*977*d)%16=1) : Excludes (a*977*d) (a*977*d) := by
  have low : 985≤d := by
    omega
  by_cases h123 : d<1097
  · exact rule977x123 ac ap am dp dm (by omega) h123 big mod
  by_cases h137 : d<1209
  · exact rule977x137 ac ap am dp dm (by omega) h137 big mod
  by_cases h151 : d<1321
  · exact rule977x151 ac ap am dp dm (by omega) h151 big mod
  by_cases h165 : d<1433
  · exact rule977x165 ac ap am dp dm (by omega) h165 big mod
  by_cases h179 : d<1545
  · exact rule977x179 ac ap am dp dm (by omega) h179 big mod
  exact rule977x193 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
