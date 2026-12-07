import TightSetup673
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate673x211 : List ℕ := [3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass673x211 : band asFor673 middle673 211 candidate673x211=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule673x211 {a d : ℕ} (ac : a<673) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1689≤d) (hi : d<1833) (big : 4578170<a*673*d) (mod : (a*673*d)%16=1) : Excludes (a*673*d) (a*673*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup673 ac ap am
  apply at_band pass673x211 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<211+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
