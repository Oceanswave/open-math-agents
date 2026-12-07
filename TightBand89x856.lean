import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x856 : List ℕ := [3, 25510350213, 5, 3, 7, 83, 3, 5, 31, 3, 13, 7, 3, 17, 313903511128, 3, 114654961844, 5, 3, 197040236061, 43, 3, 5, 13, 3, 7, 109071918459, 3, 11, 73, 3, 47, 5, 3, 150452056594, 248185220415, 3, 5, 23, 3, 67, 156801690284, 3, 50191583865, 19, 3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 37, 107445803507, 3, 71, 245608480659, 3, 11, 5, 3, 17, 342975441861, 3, 5, 224967247904, 3, 31, 208316764245, 3, 171973760739, 7, 3, 390941895859, 5, 3, 15953419873, 248368754048, 3, 5, 11, 3, 202128224275, 291271734689, 3, 7, 202333504820, 3, 104440895752, 5, 3, 11, 7, 3, 5, 17, 3, 82109105026, 13, 3, 346330338914, 330757180067, 3, 43, 5, 3, 7, 59, 3, 5, 111726028859, 3, 17, 7, 3, 429843335438, 29, 3, 133135132924, 5, 3, 110766456168, 47, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x856 : band asFor89 middle89 856 candidate89x856=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x856 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 6849≤d) (hi : d<7873) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x856 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<856+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
