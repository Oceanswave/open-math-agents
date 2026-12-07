import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x188 : List ℕ := [5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x188 : band asFor857 middle857 188 candidate857x188=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x188 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1505≤d) (hi : d<1633) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x188 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<188+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
