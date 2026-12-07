import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x204 : List ℕ := [23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x204 : band asFor857 middle857 204 candidate857x204=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x204 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1633≤d) (hi : d<1761) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x204 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<204+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
