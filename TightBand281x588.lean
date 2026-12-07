import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x588 : List ℕ := [5, 3, 89111351754, 100413825589, 3, 5, 7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3, 5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x588 : band asFor281 middle281 588 candidate281x588=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x588 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4705≤d) (hi : d<5073) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x588 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<588+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
