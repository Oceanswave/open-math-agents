import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x168 : List ℕ := [5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x168 : band asFor761 middle761 168 candidate761x168=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x168 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1345≤d) (hi : d<1489) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x168 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<168+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
