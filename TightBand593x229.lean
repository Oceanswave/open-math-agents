import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x229 : List ℕ := [3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x229 : band asFor593 middle593 229 candidate593x229=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x229 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1833≤d) (hi : d<2009) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x229 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<229+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
