import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x43 : List ℕ := [3, 12280447, 19, 3, 13, 5, 3, 37850836, 61375292, 3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x43 : band asFor337 middle337 43 candidate337x43=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x43 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 345≤d) (hi : d<657) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x43 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<43+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
