import TightBand521x66
import TightBand521x91
import TightBand521x116
import TightBand521x141
import TightBand521x166
import TightBand521x191
import TightBand521x216
import TightBand521x241
import TightBand521x266
import TightBand521x291
import TightBand521x316
import TightBand521x341
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule521 {a d : ℕ} (ac : a<521) (cd : 521<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 521*d<1520417) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  have low : 529≤d := by
    omega
  by_cases h66 : d<729
  · exact rule521x66 ac ap am dp dm (by omega) h66 big mod
  by_cases h91 : d<929
  · exact rule521x91 ac ap am dp dm (by omega) h91 big mod
  by_cases h116 : d<1129
  · exact rule521x116 ac ap am dp dm (by omega) h116 big mod
  by_cases h141 : d<1329
  · exact rule521x141 ac ap am dp dm (by omega) h141 big mod
  by_cases h166 : d<1529
  · exact rule521x166 ac ap am dp dm (by omega) h166 big mod
  by_cases h191 : d<1729
  · exact rule521x191 ac ap am dp dm (by omega) h191 big mod
  by_cases h216 : d<1929
  · exact rule521x216 ac ap am dp dm (by omega) h216 big mod
  by_cases h241 : d<2129
  · exact rule521x241 ac ap am dp dm (by omega) h241 big mod
  by_cases h266 : d<2329
  · exact rule521x266 ac ap am dp dm (by omega) h266 big mod
  by_cases h291 : d<2529
  · exact rule521x291 ac ap am dp dm (by omega) h291 big mod
  by_cases h316 : d<2729
  · exact rule521x316 ac ap am dp dm (by omega) h316 big mod
  exact rule521x341 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
