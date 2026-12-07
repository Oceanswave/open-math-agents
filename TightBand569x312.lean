import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x312 : List ℕ := [11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x312 : band asFor569 middle569 312 candidate569x312=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x312 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2497≤d) (hi : d<2681) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x312 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<312+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
