import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x247 : List ℕ := [3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x247 : band asFor673 middle673 247 candidate673x247=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x247 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1977≤d) (hi : d<2121) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x247 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<247+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
