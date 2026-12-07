import TightSetup937
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate937x163 : List ℕ := [3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass937x163 : band asFor937 middle937 163 candidate937x163=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule937x163 {a d : ℕ} (ac : a<937) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1305≤d) (hi : d<1425) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup937 ac ap am
  apply at_band pass937x163 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<163+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
