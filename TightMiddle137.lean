import TightBand137x36
import TightBand137x164
import TightBand137x292
import TightBand137x420
import TightBand137x548
import TightBand137x676
import TightBand137x804
import TightBand137x932
import TightBand137x1060
import TightBand137x1188
import TightBand137x1316
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule137 {a d : ℕ} (ac : a<137) (cd : 137<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 137*d<1520417) (big : 4578170<a*137*d) (mod : (a*137*d)%16=1) : Excludes (a*137*d) (a*137*d) := by
  have low : 289≤d := by
    have upper : a≤113 := by
      obtain ⟨A,mem,rfl⟩:=lookup137 ac ap am
      exact (by decide +kernel : ∀ A∈asFor137,A.p≤113) A mem
    have cap:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right 137 upper)
    omega
  by_cases h36 : d<1313
  · exact rule137x36 ac ap am dp dm (by omega) h36 big mod
  by_cases h164 : d<2337
  · exact rule137x164 ac ap am dp dm (by omega) h164 big mod
  by_cases h292 : d<3361
  · exact rule137x292 ac ap am dp dm (by omega) h292 big mod
  by_cases h420 : d<4385
  · exact rule137x420 ac ap am dp dm (by omega) h420 big mod
  by_cases h548 : d<5409
  · exact rule137x548 ac ap am dp dm (by omega) h548 big mod
  by_cases h676 : d<6433
  · exact rule137x676 ac ap am dp dm (by omega) h676 big mod
  by_cases h804 : d<7457
  · exact rule137x804 ac ap am dp dm (by omega) h804 big mod
  by_cases h932 : d<8481
  · exact rule137x932 ac ap am dp dm (by omega) h932 big mod
  by_cases h1060 : d<9505
  · exact rule137x1060 ac ap am dp dm (by omega) h1060 big mod
  by_cases h1188 : d<10529
  · exact rule137x1188 ac ap am dp dm (by omega) h1188 big mod
  exact rule137x1316 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
