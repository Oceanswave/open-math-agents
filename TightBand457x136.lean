import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x136 : List ℕ := [3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x136 : band asFor457 middle457 136 candidate457x136=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x136 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1089≤d) (hi : d<1297) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x136 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<136+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
