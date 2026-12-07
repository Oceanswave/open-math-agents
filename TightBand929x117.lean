import TightSetup929
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate929x117 : List ℕ := [54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass929x117 : band asFor929 middle929 117 candidate929x117=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule929x117 {a d : ℕ} (ac : a<929) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 937≤d) (hi : d<1057) (big : 4578170<a*929*d) (mod : (a*929*d)%16=1) : Excludes (a*929*d) (a*929*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup929 ac ap am
  apply at_band pass929x117 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<117+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
