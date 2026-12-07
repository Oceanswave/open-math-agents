import TightBand313x40
import TightBand313x82
import TightBand313x124
import TightBand313x166
import TightBand313x208
import TightBand313x250
import TightBand313x292
import TightBand313x334
import TightBand313x376
import TightBand313x418
import TightBand313x460
import TightBand313x502
import TightBand313x544
import TightBand313x586
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule313 {a d : ℕ} (ac : a<313) (cd : 313<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 313*d<1520417) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  have low : 321≤d := by
    omega
  by_cases h40 : d<657
  · exact rule313x40 ac ap am dp dm (by omega) h40 big mod
  by_cases h82 : d<993
  · exact rule313x82 ac ap am dp dm (by omega) h82 big mod
  by_cases h124 : d<1329
  · exact rule313x124 ac ap am dp dm (by omega) h124 big mod
  by_cases h166 : d<1665
  · exact rule313x166 ac ap am dp dm (by omega) h166 big mod
  by_cases h208 : d<2001
  · exact rule313x208 ac ap am dp dm (by omega) h208 big mod
  by_cases h250 : d<2337
  · exact rule313x250 ac ap am dp dm (by omega) h250 big mod
  by_cases h292 : d<2673
  · exact rule313x292 ac ap am dp dm (by omega) h292 big mod
  by_cases h334 : d<3009
  · exact rule313x334 ac ap am dp dm (by omega) h334 big mod
  by_cases h376 : d<3345
  · exact rule313x376 ac ap am dp dm (by omega) h376 big mod
  by_cases h418 : d<3681
  · exact rule313x418 ac ap am dp dm (by omega) h418 big mod
  by_cases h460 : d<4017
  · exact rule313x460 ac ap am dp dm (by omega) h460 big mod
  by_cases h502 : d<4353
  · exact rule313x502 ac ap am dp dm (by omega) h502 big mod
  by_cases h544 : d<4689
  · exact rule313x544 ac ap am dp dm (by omega) h544 big mod
  exact rule313x586 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
