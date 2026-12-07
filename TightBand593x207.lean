import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x207 : List ℕ := [424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x207 : band asFor593 middle593 207 candidate593x207=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x207 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1657≤d) (hi : d<1833) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x207 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<207+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
