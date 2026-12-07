import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x114 : List ℕ := [11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x114 : band asFor761 middle761 114 candidate761x114=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x114 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 913≤d) (hi : d<1057) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x114 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<114+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
