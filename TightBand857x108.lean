import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x108 : List ℕ := [5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3, 408870199, 31, 3, 561203894, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x108 : band asFor857 middle857 108 candidate857x108=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x108 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 865≤d) (hi : d<993) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x108 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<108+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
