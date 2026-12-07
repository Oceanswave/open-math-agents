import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x148 : List ℕ := [3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x148 : band asFor409 middle409 148 candidate409x148=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x148 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1185≤d) (hi : d<1441) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x148 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<148+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
