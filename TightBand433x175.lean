import TightSetup433
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate433x175 : List ℕ := [3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass433x175 : band asFor433 middle433 175 candidate433x175=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule433x175 {a d : ℕ} (ac : a<433) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1401≤d) (hi : d<1641) (big : 4578170<a*433*d) (mod : (a*433*d)%16=1) : Excludes (a*433*d) (a*433*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup433 ac ap am
  apply at_band pass433x175 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<175+30
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
