import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x292 : List ℕ := [3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x292 : band asFor457 middle457 292 candidate457x292=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x292 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2337≤d) (hi : d<2545) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x292 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<292+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
