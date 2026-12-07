import TightSetup937
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate937x178 : List ℕ := [3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass937x178 : band asFor937 middle937 178 candidate937x178=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule937x178 {a d : ℕ} (ac : a<937) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1425≤d) (hi : d<1545) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup937 ac ap am
  apply at_band pass937x178 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<178+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
