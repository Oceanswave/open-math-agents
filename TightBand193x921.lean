import TightSetup193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate193x921 : List ℕ := [342975441861, 3, 5, 224967247904, 3, 31, 208316764245, 3, 171973760739, 7, 3, 390941895859, 5, 3, 15953419873, 248368754048, 3, 5, 11, 3, 202128224275, 291271734689, 3, 7, 202333504820, 3, 104440895752, 5, 3, 11, 7, 3, 5, 17, 3, 82109105026, 13, 3, 346330338914, 330757180067, 3, 43, 5, 3, 7, 59, 3, 5, 111726028859, 3, 17, 7, 3, 429843335438, 29, 3, 133135132924, 5, 3, 110766456168, 47, 3, 5, 334487210030]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass193x921 : band asFor193 middle193 921 candidate193x921=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule193x921 {a d : ℕ} (ac : a<193) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 7369≤d) (hi : d<7881) (big : 4578170<a*193*d) (mod : (a*193*d)%16=1) : Excludes (a*193*d) (a*193*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup193 ac ap am
  apply at_band pass193x921 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<921+64
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
