import TightBand113x52
import TightBand113x180
import TightBand113x308
import TightBand113x436
import TightBand113x564
import TightBand113x692
import TightBand113x820
import TightBand113x948
import TightBand113x1076
import TightBand113x1204
import TightBand113x1332
import TightBand113x1460
import TightBand113x1588
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule113 {a d : ℕ} (ac : a<113) (cd : 113<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 113*d<1520417) (big : 4578170<a*113*d) (mod : (a*113*d)%16=1) : Excludes (a*113*d) (a*113*d) := by
  have low : 417≤d := by
    have upper : a≤97 := by
      obtain ⟨A,mem,rfl⟩:=lookup113 ac ap am
      exact (by decide +kernel : ∀ A∈asFor113,A.p≤97) A mem
    have cap:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right 113 upper)
    omega
  by_cases h52 : d<1441
  · exact rule113x52 ac ap am dp dm (by omega) h52 big mod
  by_cases h180 : d<2465
  · exact rule113x180 ac ap am dp dm (by omega) h180 big mod
  by_cases h308 : d<3489
  · exact rule113x308 ac ap am dp dm (by omega) h308 big mod
  by_cases h436 : d<4513
  · exact rule113x436 ac ap am dp dm (by omega) h436 big mod
  by_cases h564 : d<5537
  · exact rule113x564 ac ap am dp dm (by omega) h564 big mod
  by_cases h692 : d<6561
  · exact rule113x692 ac ap am dp dm (by omega) h692 big mod
  by_cases h820 : d<7585
  · exact rule113x820 ac ap am dp dm (by omega) h820 big mod
  by_cases h948 : d<8609
  · exact rule113x948 ac ap am dp dm (by omega) h948 big mod
  by_cases h1076 : d<9633
  · exact rule113x1076 ac ap am dp dm (by omega) h1076 big mod
  by_cases h1204 : d<10657
  · exact rule113x1204 ac ap am dp dm (by omega) h1204 big mod
  by_cases h1332 : d<11681
  · exact rule113x1332 ac ap am dp dm (by omega) h1332 big mod
  by_cases h1460 : d<12705
  · exact rule113x1460 ac ap am dp dm (by omega) h1460 big mod
  exact rule113x1588 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
