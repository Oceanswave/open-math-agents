import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x143 : List ℕ := [5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x143 : band asFor881 middle881 143 candidate881x143=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x143 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1145≤d) (hi : d<1273) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x143 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<143+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
