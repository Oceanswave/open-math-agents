import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x291 : List ℕ := [17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x291 : band asFor521 middle521 291 candidate521x291=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x291 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2329≤d) (hi : d<2529) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x291 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<291+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
