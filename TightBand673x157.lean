import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x157 : List ℕ := [3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x157 : band asFor673 middle673 157 candidate673x157=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x157 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1257≤d) (hi : d<1401) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x157 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<157+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
