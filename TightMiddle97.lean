import TightBand97x66
import TightBand97x194
import TightBand97x322
import TightBand97x450
import TightBand97x578
import TightBand97x706
import TightBand97x834
import TightBand97x962
import TightBand97x1090
import TightBand97x1218
import TightBand97x1346
import TightBand97x1474
import TightBand97x1602
import TightBand97x1730
import TightBand97x1858
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule97 {a d : ℕ} (ac : a<97) (cd : 97<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 97*d<1520417) (big : 4578170<a*97*d) (mod : (a*97*d)%16=1) : Excludes (a*97*d) (a*97*d) := by
  have low : 529≤d := by
    have upper : a≤89 := by
      obtain ⟨A,mem,rfl⟩:=lookup97 ac ap am
      exact (by decide +kernel : ∀ A∈asFor97,A.p≤89) A mem
    have cap:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right 97 upper)
    omega
  by_cases h66 : d<1553
  · exact rule97x66 ac ap am dp dm (by omega) h66 big mod
  by_cases h194 : d<2577
  · exact rule97x194 ac ap am dp dm (by omega) h194 big mod
  by_cases h322 : d<3601
  · exact rule97x322 ac ap am dp dm (by omega) h322 big mod
  by_cases h450 : d<4625
  · exact rule97x450 ac ap am dp dm (by omega) h450 big mod
  by_cases h578 : d<5649
  · exact rule97x578 ac ap am dp dm (by omega) h578 big mod
  by_cases h706 : d<6673
  · exact rule97x706 ac ap am dp dm (by omega) h706 big mod
  by_cases h834 : d<7697
  · exact rule97x834 ac ap am dp dm (by omega) h834 big mod
  by_cases h962 : d<8721
  · exact rule97x962 ac ap am dp dm (by omega) h962 big mod
  by_cases h1090 : d<9745
  · exact rule97x1090 ac ap am dp dm (by omega) h1090 big mod
  by_cases h1218 : d<10769
  · exact rule97x1218 ac ap am dp dm (by omega) h1218 big mod
  by_cases h1346 : d<11793
  · exact rule97x1346 ac ap am dp dm (by omega) h1346 big mod
  by_cases h1474 : d<12817
  · exact rule97x1474 ac ap am dp dm (by omega) h1474 big mod
  by_cases h1602 : d<13841
  · exact rule97x1602 ac ap am dp dm (by omega) h1602 big mod
  by_cases h1730 : d<14865
  · exact rule97x1730 ac ap am dp dm (by omega) h1730 big mod
  exact rule97x1858 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
