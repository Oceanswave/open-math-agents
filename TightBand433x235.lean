import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x235 : List ℕ := [3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x235 : band asFor433 middle433 235 candidate433x235=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x235 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1881≤d) (hi : d<2121) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x235 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<235+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
