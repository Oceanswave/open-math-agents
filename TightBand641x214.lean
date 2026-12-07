import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x214 : List ℕ := [3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x214 : band asFor641 middle641 214 candidate641x214=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x214 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1713≤d) (hi : d<1865) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x214 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<214+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
