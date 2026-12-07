import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x191 : List ℕ := [11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x191 : band asFor521 middle521 191 candidate521x191=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x191 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1529≤d) (hi : d<1729) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x191 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<191+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
