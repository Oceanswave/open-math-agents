import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x135 : List ℕ := [23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x135 : band asFor257 middle257 135 candidate257x135=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x135 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1081≤d) (hi : d<1489) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x135 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<135+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
