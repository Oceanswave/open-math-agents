import TightBand337x43
import TightBand337x82
import TightBand337x121
import TightBand337x160
import TightBand337x199
import TightBand337x238
import TightBand337x277
import TightBand337x316
import TightBand337x355
import TightBand337x394
import TightBand337x433
import TightBand337x472
import TightBand337x511
import TightBand337x550
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule337 {a d : ℕ} (ac : a<337) (cd : 337<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 337*d<1520417) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  have low : 345≤d := by
    omega
  by_cases h43 : d<657
  · exact rule337x43 ac ap am dp dm (by omega) h43 big mod
  by_cases h82 : d<969
  · exact rule337x82 ac ap am dp dm (by omega) h82 big mod
  by_cases h121 : d<1281
  · exact rule337x121 ac ap am dp dm (by omega) h121 big mod
  by_cases h160 : d<1593
  · exact rule337x160 ac ap am dp dm (by omega) h160 big mod
  by_cases h199 : d<1905
  · exact rule337x199 ac ap am dp dm (by omega) h199 big mod
  by_cases h238 : d<2217
  · exact rule337x238 ac ap am dp dm (by omega) h238 big mod
  by_cases h277 : d<2529
  · exact rule337x277 ac ap am dp dm (by omega) h277 big mod
  by_cases h316 : d<2841
  · exact rule337x316 ac ap am dp dm (by omega) h316 big mod
  by_cases h355 : d<3153
  · exact rule337x355 ac ap am dp dm (by omega) h355 big mod
  by_cases h394 : d<3465
  · exact rule337x394 ac ap am dp dm (by omega) h394 big mod
  by_cases h433 : d<3777
  · exact rule337x433 ac ap am dp dm (by omega) h433 big mod
  by_cases h472 : d<4089
  · exact rule337x472 ac ap am dp dm (by omega) h472 big mod
  by_cases h511 : d<4401
  · exact rule337x511 ac ap am dp dm (by omega) h511 big mod
  exact rule337x550 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
