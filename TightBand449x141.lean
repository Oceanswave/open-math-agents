import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x141 : List ℕ := [1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x141 : band asFor449 middle449 141 candidate449x141=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x141 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1129≤d) (hi : d<1353) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x141 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<141+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
