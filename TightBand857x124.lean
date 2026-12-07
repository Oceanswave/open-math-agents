import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x124 : List ℕ := [3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x124 : band asFor857 middle857 124 candidate857x124=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x124 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 993≤d) (hi : d<1121) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x124 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<124+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
