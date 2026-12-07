import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x225 : List ℕ := [3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x225 : band asFor449 middle449 225 candidate449x225=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x225 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1801≤d) (hi : d<2025) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x225 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<225+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
