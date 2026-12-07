import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x280 : List ℕ := [3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x280 : band asFor577 middle577 280 candidate577x280=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x280 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2241≤d) (hi : d<2425) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x280 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<280+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
