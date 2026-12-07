import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x289 : List ℕ := [3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x289 : band asFor401 middle401 289 candidate401x289=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x289 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2313≤d) (hi : d<2585) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x289 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<289+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
