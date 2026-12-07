import TightBand761x96
import TightBand761x114
import TightBand761x132
import TightBand761x150
import TightBand761x168
import TightBand761x186
import TightBand761x204
import TightBand761x222
import TightBand761x240
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule761 {a d : ℕ} (ac : a<761) (cd : 761<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 761*d<1520417) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  have low : 769≤d := by
    omega
  by_cases h96 : d<913
  · exact rule761x96 ac ap am dp dm (by omega) h96 big mod
  by_cases h114 : d<1057
  · exact rule761x114 ac ap am dp dm (by omega) h114 big mod
  by_cases h132 : d<1201
  · exact rule761x132 ac ap am dp dm (by omega) h132 big mod
  by_cases h150 : d<1345
  · exact rule761x150 ac ap am dp dm (by omega) h150 big mod
  by_cases h168 : d<1489
  · exact rule761x168 ac ap am dp dm (by omega) h168 big mod
  by_cases h186 : d<1633
  · exact rule761x186 ac ap am dp dm (by omega) h186 big mod
  by_cases h204 : d<1777
  · exact rule761x204 ac ap am dp dm (by omega) h204 big mod
  by_cases h222 : d<1921
  · exact rule761x222 ac ap am dp dm (by omega) h222 big mod
  exact rule761x240 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
