import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x586 : List ℕ := [3, 7, 5, 3, 89111351754, 100413825589, 3, 5, 7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x586 : band asFor313 middle313 586 candidate313x586=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x586 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4689≤d) (hi : d<4865) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x586 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<586+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
