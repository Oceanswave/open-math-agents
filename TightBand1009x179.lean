import TightSetup1009
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1009x179 : List ℕ := [1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1009x179 : band asFor1009 middle1009 179 candidate1009x179=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1009x179 {a d : ℕ} (ac : a<1009) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1433≤d) (hi : d<1513) (big : 4578170<a*1009*d) (mod : (a*1009*d)%16=1) : Excludes (a*1009*d) (a*1009*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1009 ac ap am
  apply at_band pass1009x179 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<179+10
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
