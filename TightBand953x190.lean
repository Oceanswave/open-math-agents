import TightSetup953
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate953x190 : List ℕ := [3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass953x190 : band asFor953 middle953 190 candidate953x190=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule953x190 {a d : ℕ} (ac : a<953) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1521≤d) (hi : d<1601) (big : 4578170<a*953*d) (mod : (a*953*d)%16=1) : Excludes (a*953*d) (a*953*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup953 ac ap am
  apply at_band pass953x190 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<190+10
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
