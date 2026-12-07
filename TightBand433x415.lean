import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x415 : List ℕ := [3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x415 : band asFor433 middle433 415 candidate433x415=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x415 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3321≤d) (hi : d<3513) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x415 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<415+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
