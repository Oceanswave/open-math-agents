import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x132 : List ℕ := [7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x132 : band asFor761 middle761 132 candidate761x132=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x132 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1057≤d) (hi : d<1201) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x132 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<132+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
