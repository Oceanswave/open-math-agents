import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x325 : List ℕ := [3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x325 : band asFor433 middle433 325 candidate433x325=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x325 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2601≤d) (hi : d<2841) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x325 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<325+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
