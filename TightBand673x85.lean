import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x85 : List ℕ := [3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13, 3, 208395403, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x85 : band asFor673 middle673 85 candidate673x85=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x85 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 681≤d) (hi : d<825) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x85 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<85+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
