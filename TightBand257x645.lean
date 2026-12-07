import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x645 : List ℕ := [13, 3, 31, 5, 3, 7, 104485485372, 3, 5, 120938186628, 3, 29, 7, 3, 58689256124, 137155328729, 3, 49964544367, 5, 3, 17, 73, 3, 5, 53, 3, 7, 19, 3, 10547931212, 11, 3, 113867540281, 5, 3, 112682169879, 104182177374, 3, 5, 13, 3, 11, 23, 3, 37, 19269607270, 3, 7, 5, 3, 67]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x645 : band asFor257 middle257 645 candidate257x645=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x645 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5161≤d) (hi : d<5569) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x645 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<645+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
