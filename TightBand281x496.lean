import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x496 : List ℕ := [3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7, 3, 17, 5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3, 19, 29, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x496 : band asFor281 middle281 496 candidate281x496=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x496 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3969≤d) (hi : d<4337) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x496 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<496+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
