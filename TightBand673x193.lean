import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x193 : List ℕ := [3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x193 : band asFor673 middle673 193 candidate673x193=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x193 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1545≤d) (hi : d<1689) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x193 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<193+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
