import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x175 : List ℕ := [3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x175 : band asFor673 middle673 175 candidate673x175=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x175 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1401≤d) (hi : d<1545) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x175 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<175+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
