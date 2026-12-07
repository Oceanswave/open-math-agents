import TightSetup929
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate929x162 : List ℕ := [1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass929x162 : band asFor929 middle929 162 candidate929x162=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule929x162 {a d : ℕ} (ac : a<929) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1297≤d) (hi : d<1417) (big : 4578170<a*929*d) (mod : (a*929*d)%16=1) : Excludes (a*929*d) (a*929*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup929 ac ap am
  apply at_band pass929x162 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<162+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
