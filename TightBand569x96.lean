import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x96 : List ℕ := [178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x96 : band asFor569 middle569 96 candidate569x96=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x96 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 769≤d) (hi : d<961) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x96 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<96+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
