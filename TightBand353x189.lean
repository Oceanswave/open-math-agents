import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x189 : List ℕ := [17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x189 : band asFor353 middle353 189 candidate353x189=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x189 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1513≤d) (hi : d<1801) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x189 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<189+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
