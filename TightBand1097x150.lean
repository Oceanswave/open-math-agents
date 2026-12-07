import TightSetup1097
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1097x150 : List ℕ := [1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1097x150 : band asFor1097 middle1097 150 candidate1097x150=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1097x150 {a d : ℕ} (ac : a<1097) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1201≤d) (hi : d<1297) (big : 4578170<a*1097*d) (mod : (a*1097*d)%16=1) : Excludes (a*1097*d) (a*1097*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1097 ac ap am
  apply at_band pass1097x150 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<150+12
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
