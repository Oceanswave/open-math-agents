import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x97 : List ℕ := [3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5, 11, 3, 447880861, 54386358, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x97 : band asFor593 middle593 97 candidate593x97=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x97 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 777≤d) (hi : d<953) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x97 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<97+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
