import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x141 : List ℕ := [1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x141 : band asFor593 middle593 141 candidate593x141=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x141 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1129≤d) (hi : d<1305) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x141 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<141+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
