import TightSetup1033
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1033x130 : List ℕ := [3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1033x130 : band asFor1033 middle1033 130 candidate1033x130=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1033x130 {a d : ℕ} (ac : a<1033) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1041≤d) (hi : d<1145) (big : 4578170<a*1033*d) (mod : (a*1033*d)%16=1) : Excludes (a*1033*d) (a*1033*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1033 ac ap am
  apply at_band pass1033x130 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<130+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
