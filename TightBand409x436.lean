import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x436 : List ℕ := [3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x436 : band asFor409 middle409 436 candidate409x436=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x436 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3489≤d) (hi : d<3721) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x436 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<436+29
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
