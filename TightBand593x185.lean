import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x185 : List ℕ := [1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x185 : band asFor593 middle593 185 candidate593x185=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x185 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1481≤d) (hi : d<1657) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x185 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<185+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
