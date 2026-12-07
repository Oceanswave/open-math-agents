import TightBand257x33
import TightBand257x84
import TightBand257x135
import TightBand257x186
import TightBand257x237
import TightBand257x288
import TightBand257x339
import TightBand257x390
import TightBand257x441
import TightBand257x492
import TightBand257x543
import TightBand257x594
import TightBand257x645
import TightBand257x696
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule257 {a d : ℕ} (ac : a<257) (cd : 257<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 257*d<1520417) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  have low : 265≤d := by
    omega
  by_cases h33 : d<673
  · exact rule257x33 ac ap am dp dm (by omega) h33 big mod
  by_cases h84 : d<1081
  · exact rule257x84 ac ap am dp dm (by omega) h84 big mod
  by_cases h135 : d<1489
  · exact rule257x135 ac ap am dp dm (by omega) h135 big mod
  by_cases h186 : d<1897
  · exact rule257x186 ac ap am dp dm (by omega) h186 big mod
  by_cases h237 : d<2305
  · exact rule257x237 ac ap am dp dm (by omega) h237 big mod
  by_cases h288 : d<2713
  · exact rule257x288 ac ap am dp dm (by omega) h288 big mod
  by_cases h339 : d<3121
  · exact rule257x339 ac ap am dp dm (by omega) h339 big mod
  by_cases h390 : d<3529
  · exact rule257x390 ac ap am dp dm (by omega) h390 big mod
  by_cases h441 : d<3937
  · exact rule257x441 ac ap am dp dm (by omega) h441 big mod
  by_cases h492 : d<4345
  · exact rule257x492 ac ap am dp dm (by omega) h492 big mod
  by_cases h543 : d<4753
  · exact rule257x543 ac ap am dp dm (by omega) h543 big mod
  by_cases h594 : d<5161
  · exact rule257x594 ac ap am dp dm (by omega) h594 big mod
  by_cases h645 : d<5569
  · exact rule257x645 ac ap am dp dm (by omega) h645 big mod
  exact rule257x696 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
