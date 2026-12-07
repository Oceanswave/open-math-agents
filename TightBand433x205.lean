import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x205 : List ℕ := [3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x205 : band asFor433 middle433 205 candidate433x205=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x205 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1641≤d) (hi : d<1881) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x205 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<205+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
