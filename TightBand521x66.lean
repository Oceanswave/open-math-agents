import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x66 : List ℕ := [23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x66 : band asFor521 middle521 66 candidate521x66=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x66 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 529≤d) (hi : d<729) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x66 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<66+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
