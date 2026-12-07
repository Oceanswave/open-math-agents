import TightBand193x25
import TightBand193x153
import TightBand193x281
import TightBand193x409
import TightBand193x537
import TightBand193x665
import TightBand193x793
import TightBand193x921
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule193 {a d : ℕ} (ac : a<193) (cd : 193<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 193*d<1520417) (big : 4578170<a*193*d) (mod : (a*193*d)%16=1) : Excludes (a*193*d) (a*193*d) := by
  have low : 201≤d := by
    omega
  by_cases h25 : d<1225
  · exact rule193x25 ac ap am dp dm (by omega) h25 big mod
  by_cases h153 : d<2249
  · exact rule193x153 ac ap am dp dm (by omega) h153 big mod
  by_cases h281 : d<3273
  · exact rule193x281 ac ap am dp dm (by omega) h281 big mod
  by_cases h409 : d<4297
  · exact rule193x409 ac ap am dp dm (by omega) h409 big mod
  by_cases h537 : d<5321
  · exact rule193x537 ac ap am dp dm (by omega) h537 big mod
  by_cases h665 : d<6345
  · exact rule193x665 ac ap am dp dm (by omega) h665 big mod
  by_cases h793 : d<7369
  · exact rule193x793 ac ap am dp dm (by omega) h793 big mod
  exact rule193x921 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
