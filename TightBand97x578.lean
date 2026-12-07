import TightSetup97
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate97x578 : List ℕ := [5, 41, 3, 2122228783, 16478757056, 3, 86218222387, 31, 3, 7, 5, 3, 89111351754, 100413825589, 3, 5, 7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3, 5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5, 3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765, 13, 3, 31, 5, 3, 7, 104485485372, 3, 5, 120938186628, 3, 29, 7, 3, 58689256124, 137155328729, 3, 49964544367, 5, 3, 17, 73, 3, 5, 53, 3, 7, 19, 3, 10547931212, 11, 3, 113867540281, 5, 3, 112682169879, 104182177374, 3, 5, 13, 3, 11, 23, 3, 37, 19269607270, 3, 7, 5, 3, 67, 14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass97x578 : band asFor97 middle97 578 candidate97x578=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule97x578 {a d : ℕ} (ac : a<97) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4625≤d) (hi : d<5649) (big : 4578170<a*97*d) (mod : (a*97*d)%16=1) : Excludes (a*97*d) (a*97*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup97 ac ap am
  apply at_band pass97x578 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<578+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
