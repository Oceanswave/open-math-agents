import TightBand937x118
import TightBand937x133
import TightBand937x148
import TightBand937x163
import TightBand937x178
import TightBand937x193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule937 {a d : ℕ} (ac : a<937) (cd : 937<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 937*d<1520417) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  have low : 945≤d := by
    omega
  by_cases h118 : d<1065
  · exact rule937x118 ac ap am dp dm (by omega) h118 big mod
  by_cases h133 : d<1185
  · exact rule937x133 ac ap am dp dm (by omega) h133 big mod
  by_cases h148 : d<1305
  · exact rule937x148 ac ap am dp dm (by omega) h148 big mod
  by_cases h163 : d<1425
  · exact rule937x163 ac ap am dp dm (by omega) h163 big mod
  by_cases h178 : d<1545
  · exact rule937x178 ac ap am dp dm (by omega) h178 big mod
  exact rule937x193 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
