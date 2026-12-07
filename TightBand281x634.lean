import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x634 : List ℕ := [3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765, 13, 3, 31, 5, 3, 7, 104485485372, 3, 5, 120938186628, 3, 29, 7, 3, 58689256124, 137155328729, 3, 49964544367, 5, 3, 17, 73, 3, 5, 53, 3, 7, 19, 3, 10547931212, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x634 : band asFor281 middle281 634 candidate281x634=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x634 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 5073≤d) (hi : d<5417) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x634 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<634+43
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
