import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x204 : List ℕ := [23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x204 : band asFor761 middle761 204 candidate761x204=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x204 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1633≤d) (hi : d<1777) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x204 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<204+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
