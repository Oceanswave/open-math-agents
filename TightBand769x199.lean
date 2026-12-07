import TightSetup769
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate769x199 : List ℕ := [3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass769x199 : band asFor769 middle769 199 candidate769x199=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule769x199 {a d : ℕ} (ac : a<769) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1593≤d) (hi : d<1729) (big : 4578170<a*769*d) (mod : (a*769*d)%16=1) : Excludes (a*769*d) (a*769*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup769 ac ap am
  apply at_band pass769x199 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<199+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
