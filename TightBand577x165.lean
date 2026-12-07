import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x165 : List ℕ := [1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x165 : band asFor577 middle577 165 candidate577x165=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x165 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1321≤d) (hi : d<1505) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x165 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<165+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
