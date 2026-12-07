import TightSetup953
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate953x148 : List ℕ := [3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass953x148 : band asFor953 middle953 148 candidate953x148=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule953x148 {a d : ℕ} (ac : a<953) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1185≤d) (hi : d<1297) (big : 4578170<a*953*d) (mod : (a*953*d)%16=1) : Excludes (a*953*d) (a*953*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup953 ac ap am
  apply at_band pass953x148 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<148+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
