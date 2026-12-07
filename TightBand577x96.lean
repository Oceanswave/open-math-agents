import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x96 : List ℕ := [178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x96 : band asFor577 middle577 96 candidate577x96=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x96 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 769≤d) (hi : d<953) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x96 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<96+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
