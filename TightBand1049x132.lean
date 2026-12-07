import TightSetup1049
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1049x132 : List ℕ := [7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1049x132 : band asFor1049 middle1049 132 candidate1049x132=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1049x132 {a d : ℕ} (ac : a<1049) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1057≤d) (hi : d<1161) (big : 4578170<a*1049*d) (mod : (a*1049*d)%16=1) : Excludes (a*1049*d) (a*1049*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1049 ac ap am
  apply at_band pass1049x132 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<132+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
