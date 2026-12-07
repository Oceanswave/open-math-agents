import TightSetup601
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate601x139 : List ℕ := [3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass601x139 : band asFor601 middle601 139 candidate601x139=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule601x139 {a d : ℕ} (ac : a<601) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1113≤d) (hi : d<1281) (big : 4578170<a*601*d) (mod : (a*601*d)%16=1) : Excludes (a*601*d) (a*601*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup601 ac ap am
  apply at_band pass601x139 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<139+21
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
