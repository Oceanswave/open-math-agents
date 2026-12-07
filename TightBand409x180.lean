import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x180 : List ℕ := [11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x180 : band asFor409 middle409 180 candidate409x180=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x180 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1441≤d) (hi : d<1697) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x180 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<180+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
