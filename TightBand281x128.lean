import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x128 : List ℕ := [5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x128 : band asFor281 middle281 128 candidate281x128=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x128 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1025≤d) (hi : d<1393) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x128 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<128+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
