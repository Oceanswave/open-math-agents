import TightSetup1033
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1033x182 : List ℕ := [31, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1033x182 : band asFor1033 middle1033 182 candidate1033x182=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1033x182 {a d : ℕ} (ac : a<1033) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1457≤d) (hi : d<1473) (big : 4578170<a*1033*d) (mod : (a*1033*d)%16=1) : Excludes (a*1033*d) (a*1033*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1033 ac ap am
  apply at_band pass1033x182 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<182+2
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
