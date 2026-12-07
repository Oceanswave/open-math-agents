import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x160 : List ℕ := [3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x160 : band asFor337 middle337 160 candidate337x160=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x160 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1281≤d) (hi : d<1593) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x160 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<160+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
