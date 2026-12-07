import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x163 : List ℕ := [3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x163 : band asFor593 middle593 163 candidate593x163=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x163 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1305≤d) (hi : d<1481) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x163 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<163+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
