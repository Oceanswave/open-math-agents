import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x124 : List ℕ := [3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x124 : band asFor313 middle313 124 candidate313x124=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x124 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 993≤d) (hi : d<1329) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x124 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<124+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
