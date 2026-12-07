import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x119 : List ℕ := [408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x119 : band asFor593 middle593 119 candidate593x119=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x119 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 953≤d) (hi : d<1129) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x119 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<119+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
