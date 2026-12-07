import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x178 : List ℕ := [3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x178 : band asFor617 middle617 178 candidate617x178=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x178 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1425≤d) (hi : d<1585) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x178 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<178+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
