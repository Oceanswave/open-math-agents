import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x290 : List ℕ := [11, 17, 3, 5, 13, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x290 : band asFor641 middle641 290 candidate641x290=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x290 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2321≤d) (hi : d<2377) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x290 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<290+7
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
