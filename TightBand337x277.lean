import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x277 : List ℕ := [3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x277 : band asFor337 middle337 277 candidate337x277=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x277 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2217≤d) (hi : d<2529) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x277 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<277+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
