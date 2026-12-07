import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x292 : List ℕ := [3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x292 : band asFor313 middle313 292 candidate313x292=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x292 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2337≤d) (hi : d<2673) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x292 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<292+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
