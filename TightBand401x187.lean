import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x187 : List ℕ := [3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x187 : band asFor401 middle401 187 candidate401x187=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x187 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1497≤d) (hi : d<1769) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x187 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<187+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
