import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x441 : List ℕ := [28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x441 : band asFor353 middle353 441 candidate353x441=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x441 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3529≤d) (hi : d<3817) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x441 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<441+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
