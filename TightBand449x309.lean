import TightSetup449
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate449x309 : List ℕ := [6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass449x309 : band asFor449 middle449 309 candidate449x309=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule449x309 {a d : ℕ} (ac : a<449) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2473≤d) (hi : d<2697) (big : 4578170<a*449*d) (mod : (a*449*d)%16=1) : Excludes (a*449*d) (a*449*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup449 ac ap am
  apply at_band pass449x309 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<309+28
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
