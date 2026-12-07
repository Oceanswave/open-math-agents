import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x55 : List ℕ := [3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5, 143276925]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x55 : band asFor433 middle433 55 candidate433x55=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x55 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 441≤d) (hi : d<681) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x55 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<55+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
