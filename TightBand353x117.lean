import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x117 : List ℕ := [54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x117 : band asFor353 middle353 117 candidate353x117=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x117 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 937≤d) (hi : d<1225) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x117 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<117+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
