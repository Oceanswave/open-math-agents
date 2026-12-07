import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x186 : List ℕ := [1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x186 : band asFor761 middle761 186 candidate761x186=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x186 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1489≤d) (hi : d<1633) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x186 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<186+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
