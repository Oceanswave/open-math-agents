import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x212 : List ℕ := [4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x212 : band asFor409 middle409 212 candidate409x212=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x212 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1697≤d) (hi : d<1953) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x212 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<212+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
