import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x98 : List ℕ := [5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x98 : band asFor617 middle617 98 candidate617x98=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x98 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 785≤d) (hi : d<945) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x98 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<98+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
