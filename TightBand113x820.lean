import TightSetup113
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate113x820 : List ℕ := [3, 93208152653, 116742003219, 3, 19, 7, 3, 13, 5, 3, 29, 61, 3, 5, 243176074272, 3, 130125527801, 37, 3, 7, 11, 3, 61210535187, 5, 3, 208153264805, 7, 3, 5, 41476557705, 3, 11, 17, 3, 205113965196, 190985967709, 3, 25510350213, 5, 3, 7, 83, 3, 5, 31, 3, 13, 7, 3, 17, 313903511128, 3, 114654961844, 5, 3, 197040236061, 43, 3, 5, 13, 3, 7, 109071918459, 3, 11, 73, 3, 47, 5, 3, 150452056594, 248185220415, 3, 5, 23, 3, 67, 156801690284, 3, 50191583865, 19, 3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 37, 107445803507, 3, 71, 245608480659, 3, 11, 5, 3, 17, 342975441861, 3, 5, 224967247904, 3, 31, 208316764245, 3, 171973760739, 7, 3, 390941895859, 5, 3, 15953419873, 248368754048, 3, 5, 11, 3, 202128224275, 291271734689, 3, 7, 202333504820, 3, 104440895752]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass113x820 : band asFor113 middle113 820 candidate113x820=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule113x820 {a d : ℕ} (ac : a<113) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 6561≤d) (hi : d<7585) (big : 4578170<a*113*d) (mod : (a*113*d)%16=1) : Excludes (a*113*d) (a*113*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup113 ac ap am
  apply at_band pass113x820 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<820+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
