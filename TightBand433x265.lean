import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x265 : List ℕ := [3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x265 : band asFor433 middle433 265 candidate433x265=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x265 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2121≤d) (hi : d<2361) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x265 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<265+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
