import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x316 : List ℕ := [3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x316 : band asFor521 middle521 316 candidate521x316=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x316 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2529≤d) (hi : d<2729) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x316 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<316+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
