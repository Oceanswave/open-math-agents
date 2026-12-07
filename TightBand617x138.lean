import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x138 : List ℕ := [5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x138 : band asFor617 middle617 138 candidate617x138=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x138 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1105≤d) (hi : d<1265) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x138 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<138+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
