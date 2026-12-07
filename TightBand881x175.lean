import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x175 : List ℕ := [3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x175 : band asFor881 middle881 175 candidate881x175=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x175 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1401≤d) (hi : d<1529) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x175 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<175+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
