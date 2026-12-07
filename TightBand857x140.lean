import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x140 : List ℕ := [19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x140 : band asFor857 middle857 140 candidate857x140=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x140 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1121≤d) (hi : d<1249) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x140 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<140+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
