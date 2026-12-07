import TightSetup1033
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1033x143 : List ℕ := [5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1033x143 : band asFor1033 middle1033 143 candidate1033x143=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1033x143 {a d : ℕ} (ac : a<1033) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1145≤d) (hi : d<1249) (big : 4578170<a*1033*d) (mod : (a*1033*d)%16=1) : Excludes (a*1033*d) (a*1033*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1033 ac ap am
  apply at_band pass1033x143 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<143+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
