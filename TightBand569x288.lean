import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x288 : List ℕ := [5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x288 : band asFor569 middle569 288 candidate569x288=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x288 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2305≤d) (hi : d<2497) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x288 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<288+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
