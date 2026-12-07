import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x120 : List ℕ := [31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x120 : band asFor569 middle569 120 candidate569x120=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x120 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 961≤d) (hi : d<1153) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x120 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<120+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
