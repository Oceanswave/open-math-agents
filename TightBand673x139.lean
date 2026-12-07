import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x139 : List ℕ := [3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x139 : band asFor673 middle673 139 candidate673x139=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x139 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1113≤d) (hi : d<1257) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x139 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<139+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
