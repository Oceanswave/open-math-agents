import TightSetup929
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate929x177 : List ℕ := [13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass929x177 : band asFor929 middle929 177 candidate929x177=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule929x177 {a d : ℕ} (ac : a<929) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1417≤d) (hi : d<1537) (big : 4578170<a*929*d) (mod : (a*929*d)%16=1) : Excludes (a*929*d) (a*929*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup929 ac ap am
  apply at_band pass929x177 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<177+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
