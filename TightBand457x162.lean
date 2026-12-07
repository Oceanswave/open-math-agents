import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x162 : List ℕ := [1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x162 : band asFor457 middle457 162 candidate457x162=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x162 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1297≤d) (hi : d<1505) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x162 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<162+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
