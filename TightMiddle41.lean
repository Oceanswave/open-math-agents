import TightBand41x821
import TightBand41x949
import TightBand41x1077
import TightBand41x1205
import TightBand41x1333
import TightBand41x1461
import TightBand41x1589
import TightBand41x1717
import TightBand41x1845
import TightBand41x1973
import TightBand41x2101
import TightBand41x2229
import TightBand41x2357
import TightBand41x2485
import TightBand41x2613
import TightBand41x2741
import TightBand41x2869
import TightBand41x2997
import TightBand41x3125
import TightBand41x3253
import TightBand41x3381
import TightBand41x3509
import TightBand41x3637
import TightBand41x3765
import TightBand41x3893
import TightBand41x4021
import TightBand41x4149
import TightBand41x4277
import TightBand41x4405
import TightBand41x4533
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule41 {a d : ℕ} (ac : a<41) (cd : 41<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 41*d<1520417) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  have low : 6569≤d := by
    have upper : a≤17 := by
      obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
      exact (by decide +kernel : ∀ A∈asFor41,A.p≤17) A mem
    have cap:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right 41 upper)
    omega
  by_cases h821 : d<7593
  · exact rule41x821 ac ap am dp dm (by omega) h821 big mod
  by_cases h949 : d<8617
  · exact rule41x949 ac ap am dp dm (by omega) h949 big mod
  by_cases h1077 : d<9641
  · exact rule41x1077 ac ap am dp dm (by omega) h1077 big mod
  by_cases h1205 : d<10665
  · exact rule41x1205 ac ap am dp dm (by omega) h1205 big mod
  by_cases h1333 : d<11689
  · exact rule41x1333 ac ap am dp dm (by omega) h1333 big mod
  by_cases h1461 : d<12713
  · exact rule41x1461 ac ap am dp dm (by omega) h1461 big mod
  by_cases h1589 : d<13737
  · exact rule41x1589 ac ap am dp dm (by omega) h1589 big mod
  by_cases h1717 : d<14761
  · exact rule41x1717 ac ap am dp dm (by omega) h1717 big mod
  by_cases h1845 : d<15785
  · exact rule41x1845 ac ap am dp dm (by omega) h1845 big mod
  by_cases h1973 : d<16809
  · exact rule41x1973 ac ap am dp dm (by omega) h1973 big mod
  by_cases h2101 : d<17833
  · exact rule41x2101 ac ap am dp dm (by omega) h2101 big mod
  by_cases h2229 : d<18857
  · exact rule41x2229 ac ap am dp dm (by omega) h2229 big mod
  by_cases h2357 : d<19881
  · exact rule41x2357 ac ap am dp dm (by omega) h2357 big mod
  by_cases h2485 : d<20905
  · exact rule41x2485 ac ap am dp dm (by omega) h2485 big mod
  by_cases h2613 : d<21929
  · exact rule41x2613 ac ap am dp dm (by omega) h2613 big mod
  by_cases h2741 : d<22953
  · exact rule41x2741 ac ap am dp dm (by omega) h2741 big mod
  by_cases h2869 : d<23977
  · exact rule41x2869 ac ap am dp dm (by omega) h2869 big mod
  by_cases h2997 : d<25001
  · exact rule41x2997 ac ap am dp dm (by omega) h2997 big mod
  by_cases h3125 : d<26025
  · exact rule41x3125 ac ap am dp dm (by omega) h3125 big mod
  by_cases h3253 : d<27049
  · exact rule41x3253 ac ap am dp dm (by omega) h3253 big mod
  by_cases h3381 : d<28073
  · exact rule41x3381 ac ap am dp dm (by omega) h3381 big mod
  by_cases h3509 : d<29097
  · exact rule41x3509 ac ap am dp dm (by omega) h3509 big mod
  by_cases h3637 : d<30121
  · exact rule41x3637 ac ap am dp dm (by omega) h3637 big mod
  by_cases h3765 : d<31145
  · exact rule41x3765 ac ap am dp dm (by omega) h3765 big mod
  by_cases h3893 : d<32169
  · exact rule41x3893 ac ap am dp dm (by omega) h3893 big mod
  by_cases h4021 : d<33193
  · exact rule41x4021 ac ap am dp dm (by omega) h4021 big mod
  by_cases h4149 : d<34217
  · exact rule41x4149 ac ap am dp dm (by omega) h4149 big mod
  by_cases h4277 : d<35241
  · exact rule41x4277 ac ap am dp dm (by omega) h4277 big mod
  by_cases h4405 : d<36265
  · exact rule41x4405 ac ap am dp dm (by omega) h4405 big mod
  exact rule41x4533 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
