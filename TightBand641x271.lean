import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x271 : List ℕ := [3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x271 : band asFor641 middle641 271 candidate641x271=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x271 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2169≤d) (hi : d<2321) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x271 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<271+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
