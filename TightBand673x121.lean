import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x121 : List ℕ := [3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x121 : band asFor673 middle673 121 candidate673x121=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x121 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 969≤d) (hi : d<1113) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x121 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<121+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
