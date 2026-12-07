import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x492 : List ℕ := [31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7, 3, 17, 5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3, 19, 29, 3, 4754155122]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x492 : band asFor257 middle257 492 candidate257x492=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x492 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3937≤d) (hi : d<4345) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x492 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<492+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
