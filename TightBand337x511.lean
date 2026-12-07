import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x511 : List ℕ := [3, 17, 5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3, 19, 29, 3, 4754155122, 5, 3, 7, 17, 3, 5, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x511 : band asFor337 middle337 511 candidate337x511=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x511 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4089≤d) (hi : d<4401) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x511 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<511+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
