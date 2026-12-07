import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x168 : List ℕ := [5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x168 : band asFor569 middle569 168 candidate569x168=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x168 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1345≤d) (hi : d<1537) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x168 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<168+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
