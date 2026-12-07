import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x207 : List ℕ := [424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x207 : band asFor881 middle881 207 candidate881x207=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x207 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1657≤d) (hi : d<1729) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x207 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<207+9
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
