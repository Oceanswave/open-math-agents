import TightBand89x88
import TightBand89x216
import TightBand89x344
import TightBand89x472
import TightBand89x600
import TightBand89x728
import TightBand89x856
import TightBand89x984
import TightBand89x1112
import TightBand89x1240
import TightBand89x1368
import TightBand89x1496
import TightBand89x1624
import TightBand89x1752
import TightBand89x1880
import TightBand89x2008
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule89 {a d : ℕ} (ac : a<89) (cd : 89<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 89*d<1520417) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  have low : 705≤d := by
    have upper : a≤73 := by
      obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
      exact (by decide +kernel : ∀ A∈asFor89,A.p≤73) A mem
    have cap:=Nat.mul_le_mul_right d (Nat.mul_le_mul_right 89 upper)
    omega
  by_cases h88 : d<1729
  · exact rule89x88 ac ap am dp dm (by omega) h88 big mod
  by_cases h216 : d<2753
  · exact rule89x216 ac ap am dp dm (by omega) h216 big mod
  by_cases h344 : d<3777
  · exact rule89x344 ac ap am dp dm (by omega) h344 big mod
  by_cases h472 : d<4801
  · exact rule89x472 ac ap am dp dm (by omega) h472 big mod
  by_cases h600 : d<5825
  · exact rule89x600 ac ap am dp dm (by omega) h600 big mod
  by_cases h728 : d<6849
  · exact rule89x728 ac ap am dp dm (by omega) h728 big mod
  by_cases h856 : d<7873
  · exact rule89x856 ac ap am dp dm (by omega) h856 big mod
  by_cases h984 : d<8897
  · exact rule89x984 ac ap am dp dm (by omega) h984 big mod
  by_cases h1112 : d<9921
  · exact rule89x1112 ac ap am dp dm (by omega) h1112 big mod
  by_cases h1240 : d<10945
  · exact rule89x1240 ac ap am dp dm (by omega) h1240 big mod
  by_cases h1368 : d<11969
  · exact rule89x1368 ac ap am dp dm (by omega) h1368 big mod
  by_cases h1496 : d<12993
  · exact rule89x1496 ac ap am dp dm (by omega) h1496 big mod
  by_cases h1624 : d<14017
  · exact rule89x1624 ac ap am dp dm (by omega) h1624 big mod
  by_cases h1752 : d<15041
  · exact rule89x1752 ac ap am dp dm (by omega) h1752 big mod
  by_cases h1880 : d<16065
  · exact rule89x1880 ac ap am dp dm (by omega) h1880 big mod
  exact rule89x2008 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
