import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x211 : List ℕ := [3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x211 : band asFor577 middle577 211 candidate577x211=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x211 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1689≤d) (hi : d<1873) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x211 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<211+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
