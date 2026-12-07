import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x234 : List ℕ := [5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x234 : band asFor577 middle577 234 candidate577x234=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x234 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1873≤d) (hi : d<2057) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x234 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<234+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
