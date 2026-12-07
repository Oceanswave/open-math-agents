import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x251 : List ℕ := [7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x251 : band asFor593 middle593 251 candidate593x251=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x251 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2009≤d) (hi : d<2185) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x251 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<251+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
