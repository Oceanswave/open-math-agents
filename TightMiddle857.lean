import TightBand857x108
import TightBand857x124
import TightBand857x140
import TightBand857x156
import TightBand857x172
import TightBand857x188
import TightBand857x204
import TightBand857x220
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule857 {a d : ℕ} (ac : a<857) (cd : 857<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 857*d<1520417) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  have low : 865≤d := by
    omega
  by_cases h108 : d<993
  · exact rule857x108 ac ap am dp dm (by omega) h108 big mod
  by_cases h124 : d<1121
  · exact rule857x124 ac ap am dp dm (by omega) h124 big mod
  by_cases h140 : d<1249
  · exact rule857x140 ac ap am dp dm (by omega) h140 big mod
  by_cases h156 : d<1377
  · exact rule857x156 ac ap am dp dm (by omega) h156 big mod
  by_cases h172 : d<1505
  · exact rule857x172 ac ap am dp dm (by omega) h172 big mod
  by_cases h188 : d<1633
  · exact rule857x188 ac ap am dp dm (by omega) h188 big mod
  by_cases h204 : d<1761
  · exact rule857x204 ac ap am dp dm (by omega) h204 big mod
  exact rule857x220 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
