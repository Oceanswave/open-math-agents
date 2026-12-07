import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x316 : List ℕ := [3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x316 : band asFor337 middle337 316 candidate337x316=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x316 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2529≤d) (hi : d<2841) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x316 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<316+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
