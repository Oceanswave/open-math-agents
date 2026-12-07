import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x441 : List ℕ := [28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x441 : band asFor257 middle257 441 candidate257x441=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x441 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3529≤d) (hi : d<3937) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x441 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<441+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
