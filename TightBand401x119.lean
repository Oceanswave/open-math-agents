import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x119 : List ℕ := [408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x119 : band asFor401 middle401 119 candidate401x119=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x119 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 953≤d) (hi : d<1225) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x119 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<119+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
