import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x144 : List ℕ := [478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x144 : band asFor569 middle569 144 candidate569x144=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x144 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1153≤d) (hi : d<1345) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x144 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<144+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
