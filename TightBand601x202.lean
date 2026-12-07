import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x202 : List ℕ := [3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x202 : band asFor601 middle601 202 candidate601x202=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x202 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1617≤d) (hi : d<1785) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x202 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<202+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
