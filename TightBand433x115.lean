import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x115 : List ℕ := [3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x115 : band asFor433 middle433 115 candidate433x115=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x115 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 921≤d) (hi : d<1161) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x115 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<115+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
