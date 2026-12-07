import TightSetup881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate881x127 : List ℕ := [3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass881x127 : band asFor881 middle881 127 candidate881x127=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule881x127 {a d : ℕ} (ac : a<881) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1017≤d) (hi : d<1145) (big : 4578170<a*881*d) (mod : (a*881*d)%16=1) : Excludes (a*881*d) (a*881*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup881 ac ap am
  apply at_band pass881x127 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<127+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
