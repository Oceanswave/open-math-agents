import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x238 : List ℕ := [3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x238 : band asFor337 middle337 238 candidate337x238=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x238 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1905≤d) (hi : d<2217) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x238 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<238+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
