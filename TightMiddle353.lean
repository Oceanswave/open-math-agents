import TightBand353x45
import TightBand353x81
import TightBand353x117
import TightBand353x153
import TightBand353x189
import TightBand353x225
import TightBand353x261
import TightBand353x297
import TightBand353x333
import TightBand353x369
import TightBand353x405
import TightBand353x441
import TightBand353x477
import TightBand353x513
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule353 {a d : ℕ} (ac : a<353) (cd : 353<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 353*d<1520417) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  have low : 361≤d := by
    omega
  by_cases h45 : d<649
  · exact rule353x45 ac ap am dp dm (by omega) h45 big mod
  by_cases h81 : d<937
  · exact rule353x81 ac ap am dp dm (by omega) h81 big mod
  by_cases h117 : d<1225
  · exact rule353x117 ac ap am dp dm (by omega) h117 big mod
  by_cases h153 : d<1513
  · exact rule353x153 ac ap am dp dm (by omega) h153 big mod
  by_cases h189 : d<1801
  · exact rule353x189 ac ap am dp dm (by omega) h189 big mod
  by_cases h225 : d<2089
  · exact rule353x225 ac ap am dp dm (by omega) h225 big mod
  by_cases h261 : d<2377
  · exact rule353x261 ac ap am dp dm (by omega) h261 big mod
  by_cases h297 : d<2665
  · exact rule353x297 ac ap am dp dm (by omega) h297 big mod
  by_cases h333 : d<2953
  · exact rule353x333 ac ap am dp dm (by omega) h333 big mod
  by_cases h369 : d<3241
  · exact rule353x369 ac ap am dp dm (by omega) h369 big mod
  by_cases h405 : d<3529
  · exact rule353x405 ac ap am dp dm (by omega) h405 big mod
  by_cases h441 : d<3817
  · exact rule353x441 ac ap am dp dm (by omega) h441 big mod
  by_cases h477 : d<4105
  · exact rule353x477 ac ap am dp dm (by omega) h477 big mod
  exact rule353x513 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
