import TightSetup937
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate937x193 : List ℕ := [3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass937x193 : band asFor937 middle937 193 candidate937x193=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule937x193 {a d : ℕ} (ac : a<937) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1545≤d) (hi : d<1625) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup937 ac ap am
  apply at_band pass937x193 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<193+10
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
