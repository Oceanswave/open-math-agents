import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x145 : List ℕ := [3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x145 : band asFor433 middle433 145 candidate433x145=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x145 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1161≤d) (hi : d<1401) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x145 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<145+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
