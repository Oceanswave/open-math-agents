import TightSetup233
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate233x414 : List ℕ := [8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7, 3, 17, 5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3, 19, 29, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass233x414 : band asFor233 middle233 414 candidate233x414=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule233x414 {a d : ℕ} (ac : a<233) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3313≤d) (hi : d<4337) (big : 4578170<a*233*d) (mod : (a*233*d)%16=1) : Excludes (a*233*d) (a*233*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup233 ac ap am
  apply at_band pass233x414 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<414+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
