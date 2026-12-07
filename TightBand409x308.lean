import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x308 : List ℕ := [5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x308 : band asFor409 middle409 308 candidate409x308=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x308 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2465≤d) (hi : d<2721) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x308 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<308+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
