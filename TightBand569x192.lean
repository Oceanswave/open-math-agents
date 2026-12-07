import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x192 : List ℕ := [29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x192 : band asFor569 middle569 192 candidate569x192=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x192 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1537≤d) (hi : d<1729) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x192 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<192+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
