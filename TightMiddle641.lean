import TightBand641x81
import TightBand641x100
import TightBand641x119
import TightBand641x138
import TightBand641x157
import TightBand641x176
import TightBand641x195
import TightBand641x214
import TightBand641x233
import TightBand641x252
import TightBand641x271
import TightBand641x290
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule641 {a d : ℕ} (ac : a<641) (cd : 641<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 641*d<1520417) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  have low : 649≤d := by
    omega
  by_cases h81 : d<801
  · exact rule641x81 ac ap am dp dm (by omega) h81 big mod
  by_cases h100 : d<953
  · exact rule641x100 ac ap am dp dm (by omega) h100 big mod
  by_cases h119 : d<1105
  · exact rule641x119 ac ap am dp dm (by omega) h119 big mod
  by_cases h138 : d<1257
  · exact rule641x138 ac ap am dp dm (by omega) h138 big mod
  by_cases h157 : d<1409
  · exact rule641x157 ac ap am dp dm (by omega) h157 big mod
  by_cases h176 : d<1561
  · exact rule641x176 ac ap am dp dm (by omega) h176 big mod
  by_cases h195 : d<1713
  · exact rule641x195 ac ap am dp dm (by omega) h195 big mod
  by_cases h214 : d<1865
  · exact rule641x214 ac ap am dp dm (by omega) h214 big mod
  by_cases h233 : d<2017
  · exact rule641x233 ac ap am dp dm (by omega) h233 big mod
  by_cases h252 : d<2169
  · exact rule641x252 ac ap am dp dm (by omega) h252 big mod
  by_cases h271 : d<2321
  · exact rule641x271 ac ap am dp dm (by omega) h271 big mod
  exact rule641x290 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
