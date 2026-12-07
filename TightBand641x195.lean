import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x195 : List ℕ := [7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x195 : band asFor641 middle641 195 candidate641x195=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x195 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1561≤d) (hi : d<1713) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x195 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<195+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
