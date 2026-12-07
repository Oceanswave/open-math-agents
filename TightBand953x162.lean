import TightSetup953
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate953x162 : List ℕ := [1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass953x162 : band asFor953 middle953 162 candidate953x162=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule953x162 {a d : ℕ} (ac : a<953) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1297≤d) (hi : d<1409) (big : 4578170<a*953*d) (mod : (a*953*d)%16=1) : Excludes (a*953*d) (a*953*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup953 ac ap am
  apply at_band pass953x162 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<162+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
