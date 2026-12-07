import TightSetup1009
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1009x140 : List ℕ := [19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1009x140 : band asFor1009 middle1009 140 candidate1009x140=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1009x140 {a d : ℕ} (ac : a<1009) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1121≤d) (hi : d<1225) (big : 4578170<a*1009*d) (mod : (a*1009*d)%16=1) : Excludes (a*1009*d) (a*1009*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1009 ac ap am
  apply at_band pass1009x140 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<140+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
