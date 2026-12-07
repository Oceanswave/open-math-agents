import TightSetup937
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate937x118 : List ℕ := [3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass937x118 : band asFor937 middle937 118 candidate937x118=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule937x118 {a d : ℕ} (ac : a<937) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 945≤d) (hi : d<1065) (big : 4578170<a*937*d) (mod : (a*937*d)%16=1) : Excludes (a*937*d) (a*937*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup937 ac ap am
  apply at_band pass937x118 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<118+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
