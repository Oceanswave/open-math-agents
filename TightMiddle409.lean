import TightBand409x52
import TightBand409x84
import TightBand409x116
import TightBand409x148
import TightBand409x180
import TightBand409x212
import TightBand409x244
import TightBand409x276
import TightBand409x308
import TightBand409x340
import TightBand409x372
import TightBand409x404
import TightBand409x436
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule409 {a d : ℕ} (ac : a<409) (cd : 409<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 409*d<1520417) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  have low : 417≤d := by
    omega
  by_cases h52 : d<673
  · exact rule409x52 ac ap am dp dm (by omega) h52 big mod
  by_cases h84 : d<929
  · exact rule409x84 ac ap am dp dm (by omega) h84 big mod
  by_cases h116 : d<1185
  · exact rule409x116 ac ap am dp dm (by omega) h116 big mod
  by_cases h148 : d<1441
  · exact rule409x148 ac ap am dp dm (by omega) h148 big mod
  by_cases h180 : d<1697
  · exact rule409x180 ac ap am dp dm (by omega) h180 big mod
  by_cases h212 : d<1953
  · exact rule409x212 ac ap am dp dm (by omega) h212 big mod
  by_cases h244 : d<2209
  · exact rule409x244 ac ap am dp dm (by omega) h244 big mod
  by_cases h276 : d<2465
  · exact rule409x276 ac ap am dp dm (by omega) h276 big mod
  by_cases h308 : d<2721
  · exact rule409x308 ac ap am dp dm (by omega) h308 big mod
  by_cases h340 : d<2977
  · exact rule409x340 ac ap am dp dm (by omega) h340 big mod
  by_cases h372 : d<3233
  · exact rule409x372 ac ap am dp dm (by omega) h372 big mod
  by_cases h404 : d<3489
  · exact rule409x404 ac ap am dp dm (by omega) h404 big mod
  exact rule409x436 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
