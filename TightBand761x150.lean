import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x150 : List ℕ := [1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x150 : band asFor761 middle761 150 candidate761x150=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x150 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1201≤d) (hi : d<1345) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x150 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<150+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
