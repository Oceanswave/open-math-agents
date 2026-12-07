import TightSetup1097
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1097x162 : List ℕ := [1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1097x162 : band asFor1097 middle1097 162 candidate1097x162=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1097x162 {a d : ℕ} (ac : a<1097) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1297≤d) (hi : d<1393) (big : 4578170<a*1097*d) (mod : (a*1097*d)%16=1) : Excludes (a*1097*d) (a*1097*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1097 ac ap am
  apply at_band pass1097x162 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<162+12
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
