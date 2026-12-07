import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x156 : List ℕ := [1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x156 : band asFor857 middle857 156 candidate857x156=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x156 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1249≤d) (hi : d<1377) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x156 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<156+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
