import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x81 : List ℕ := [11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x81 : band asFor353 middle353 81 candidate353x81=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x81 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 649≤d) (hi : d<937) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x81 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<81+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
