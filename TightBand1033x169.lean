import TightSetup1033
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1033x169 : List ℕ := [3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1033x169 : band asFor1033 middle1033 169 candidate1033x169=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1033x169 {a d : ℕ} (ac : a<1033) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1353≤d) (hi : d<1457) (big : 4578170<a*1033*d) (mod : (a*1033*d)%16=1) : Excludes (a*1033*d) (a*1033*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1033 ac ap am
  apply at_band pass1033x169 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<169+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
