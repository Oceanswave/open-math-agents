import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x186 : List ℕ := [1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x186 : band asFor257 middle257 186 candidate257x186=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x186 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1489≤d) (hi : d<1897) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x186 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<186+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
