import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x295 : List ℕ := [3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x295 : band asFor593 middle593 295 candidate593x295=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x295 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2361≤d) (hi : d<2537) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x295 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<295+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
