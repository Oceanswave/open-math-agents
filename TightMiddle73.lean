import TightBand73x191
import TightBand73x319
import TightBand73x447
import TightBand73x575
import TightBand73x703
import TightBand73x831
import TightBand73x959
import TightBand73x1087
import TightBand73x1215
import TightBand73x1343
import TightBand73x1471
import TightBand73x1599
import TightBand73x1727
import TightBand73x1855
import TightBand73x1983
import TightBand73x2111
import TightBand73x2239
import TightBand73x2367
import TightBand73x2495
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule73 {a d : ℕ} (ac : a<73) (cd : 73<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 73*d<1520417) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  have low : 1529≤d := by
    have upper : a≤41 := by
      obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
      exact (by decide +kernel : ∀ A∈asFor73,A.p≤41) A mem
    have cap:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right 73 upper)
    omega
  by_cases h191 : d<2553
  · exact rule73x191 ac ap am dp dm (by omega) h191 big mod
  by_cases h319 : d<3577
  · exact rule73x319 ac ap am dp dm (by omega) h319 big mod
  by_cases h447 : d<4601
  · exact rule73x447 ac ap am dp dm (by omega) h447 big mod
  by_cases h575 : d<5625
  · exact rule73x575 ac ap am dp dm (by omega) h575 big mod
  by_cases h703 : d<6649
  · exact rule73x703 ac ap am dp dm (by omega) h703 big mod
  by_cases h831 : d<7673
  · exact rule73x831 ac ap am dp dm (by omega) h831 big mod
  by_cases h959 : d<8697
  · exact rule73x959 ac ap am dp dm (by omega) h959 big mod
  by_cases h1087 : d<9721
  · exact rule73x1087 ac ap am dp dm (by omega) h1087 big mod
  by_cases h1215 : d<10745
  · exact rule73x1215 ac ap am dp dm (by omega) h1215 big mod
  by_cases h1343 : d<11769
  · exact rule73x1343 ac ap am dp dm (by omega) h1343 big mod
  by_cases h1471 : d<12793
  · exact rule73x1471 ac ap am dp dm (by omega) h1471 big mod
  by_cases h1599 : d<13817
  · exact rule73x1599 ac ap am dp dm (by omega) h1599 big mod
  by_cases h1727 : d<14841
  · exact rule73x1727 ac ap am dp dm (by omega) h1727 big mod
  by_cases h1855 : d<15865
  · exact rule73x1855 ac ap am dp dm (by omega) h1855 big mod
  by_cases h1983 : d<16889
  · exact rule73x1983 ac ap am dp dm (by omega) h1983 big mod
  by_cases h2111 : d<17913
  · exact rule73x2111 ac ap am dp dm (by omega) h2111 big mod
  by_cases h2239 : d<18937
  · exact rule73x2239 ac ap am dp dm (by omega) h2239 big mod
  by_cases h2367 : d<19961
  · exact rule73x2367 ac ap am dp dm (by omega) h2367 big mod
  exact rule73x2495 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
