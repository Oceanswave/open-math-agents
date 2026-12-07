import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x594 : List ℕ := [7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3, 5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5, 3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x594 : band asFor257 middle257 594 candidate257x594=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x594 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4753≤d) (hi : d<5161) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x594 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<594+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
