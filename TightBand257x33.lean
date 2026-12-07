import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x33 : List ℕ := [5, 3, 1340430, 17, 3, 5, 17624592, 3, 7, 35979553, 3, 12280447, 19, 3, 13, 5, 3, 37850836, 61375292, 3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x33 : band asFor257 middle257 33 candidate257x33=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x33 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 265≤d) (hi : d<673) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x33 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<33+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
