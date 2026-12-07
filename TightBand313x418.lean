import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x418 : List ℕ := [3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x418 : band asFor313 middle313 418 candidate313x418=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x418 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3345≤d) (hi : d<3681) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x418 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<418+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
