import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x222 : List ℕ := [4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x222 : band asFor761 middle761 222 candidate761x222=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x222 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1777≤d) (hi : d<1921) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x222 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<222+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
