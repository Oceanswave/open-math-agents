import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x121 : List ℕ := [3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x121 : band asFor337 middle337 121 candidate337x121=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x121 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 969≤d) (hi : d<1281) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x121 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<121+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
