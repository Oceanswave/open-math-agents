import TightSetup953
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate953x120 : List ℕ := [31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass953x120 : band asFor953 middle953 120 candidate953x120=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule953x120 {a d : ℕ} (ac : a<953) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 961≤d) (hi : d<1073) (big : 4578170<a*953*d) (mod : (a*953*d)%16=1) : Excludes (a*953*d) (a*953*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup953 ac ap am
  apply at_band pass953x120 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<120+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
