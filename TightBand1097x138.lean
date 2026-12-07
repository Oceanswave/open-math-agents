import TightSetup1097
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1097x138 : List ℕ := [5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1097x138 : band asFor1097 middle1097 138 candidate1097x138=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1097x138 {a d : ℕ} (ac : a<1097) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1105≤d) (hi : d<1201) (big : 4578170<a*1097*d) (mod : (a*1097*d)%16=1) : Excludes (a*1097*d) (a*1097*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1097 ac ap am
  apply at_band pass1097x138 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<138+12
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
