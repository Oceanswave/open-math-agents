import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x111 : List ℕ := [7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x111 : band asFor881 middle881 111 candidate881x111=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x111 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 889≤d) (hi : d<1017) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x111 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<111+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
