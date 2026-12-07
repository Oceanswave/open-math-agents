import TightSetup937
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate937x133 : List ℕ := [3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass937x133 : band asFor937 middle937 133 candidate937x133=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule937x133 {a d : ℕ} (ac : a<937) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1065≤d) (hi : d<1185) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup937 ac ap am
  apply at_band pass937x133 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<133+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
