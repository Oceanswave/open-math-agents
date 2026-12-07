import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x110 : List ℕ := [19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x110 : band asFor457 middle457 110 candidate457x110=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x110 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 881≤d) (hi : d<1089) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x110 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<110+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
