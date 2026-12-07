import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x600 : List ℕ := [10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3, 5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5, 3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765, 13, 3, 31, 5, 3, 7, 104485485372, 3, 5, 120938186628, 3, 29, 7, 3, 58689256124, 137155328729, 3, 49964544367, 5, 3, 17, 73, 3, 5, 53, 3, 7, 19, 3, 10547931212, 11, 3, 113867540281, 5, 3, 112682169879, 104182177374, 3, 5, 13, 3, 11, 23, 3, 37, 19269607270, 3, 7, 5, 3, 67, 14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971, 3, 73698999393, 5, 3, 13, 156502627750, 3, 5, 29, 3, 17, 114121051886, 3, 11, 7, 3, 53, 5, 3, 55494248720, 37, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x600 : band asFor89 middle89 600 candidate89x600=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x600 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4801≤d) (hi : d<5825) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x600 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<600+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
