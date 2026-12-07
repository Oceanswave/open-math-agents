import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x188 : List ℕ := [5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x188 : band asFor457 middle457 188 candidate457x188=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x188 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1505≤d) (hi : d<1713) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x188 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<188+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
