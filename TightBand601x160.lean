import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x160 : List ℕ := [3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x160 : band asFor601 middle601 160 candidate601x160=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x160 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1281≤d) (hi : d<1449) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x160 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<160+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
