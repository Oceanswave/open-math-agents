import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x385 : List ℕ := [3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x385 : band asFor433 middle433 385 candidate433x385=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x385 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3081≤d) (hi : d<3321) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x385 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<385+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
