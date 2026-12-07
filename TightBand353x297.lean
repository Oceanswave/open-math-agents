import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x297 : List ℕ := [8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x297 : band asFor353 middle353 297 candidate353x297=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x297 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2377≤d) (hi : d<2665) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x297 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<297+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
