import TightBand881x111
import TightBand881x127
import TightBand881x143
import TightBand881x159
import TightBand881x175
import TightBand881x191
import TightBand881x207
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule881 {a d : ℕ} (ac : a<881) (cd : 881<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 881*d<1520417) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  have low : 889≤d := by
    omega
  by_cases h111 : d<1017
  · exact rule881x111 ac ap am dp dm (by omega) h111 big mod
  by_cases h127 : d<1145
  · exact rule881x127 ac ap am dp dm (by omega) h127 big mod
  by_cases h143 : d<1273
  · exact rule881x143 ac ap am dp dm (by omega) h143 big mod
  by_cases h159 : d<1401
  · exact rule881x159 ac ap am dp dm (by omega) h159 big mod
  by_cases h175 : d<1529
  · exact rule881x175 ac ap am dp dm (by omega) h175 big mod
  by_cases h191 : d<1657
  · exact rule881x191 ac ap am dp dm (by omega) h191 big mod
  exact rule881x207 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
