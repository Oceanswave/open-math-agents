import TightSetup137
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate137x932 : List ℕ := [390941895859, 5, 3, 15953419873, 248368754048, 3, 5, 11, 3, 202128224275, 291271734689, 3, 7, 202333504820, 3, 104440895752, 5, 3, 11, 7, 3, 5, 17, 3, 82109105026, 13, 3, 346330338914, 330757180067, 3, 43, 5, 3, 7, 59, 3, 5, 111726028859, 3, 17, 7, 3, 429843335438, 29, 3, 133135132924, 5, 3, 110766456168, 47, 3, 5, 334487210030, 3, 7, 53, 3, 41, 89, 3, 478722651832, 5, 3, 19, 13, 3, 5, 49839873574, 3, 400403141358, 307326145980, 3, 29, 11, 3, 7, 5, 3, 279498215048, 323975231182, 3, 5, 7, 3, 11, 79, 3, 31, 14023875170, 3, 13, 5, 3, 59, 406067943118, 3, 5, 367621979731, 3, 73, 23, 3, 137189146163, 7, 3, 176204347054, 5, 3, 53, 486896762465, 3, 5, 135100486274, 3, 78336708875, 575236057718, 3, 7, 31, 3, 19, 5, 3, 23, 7, 3, 5, 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass137x932 : band asFor137 middle137 932 candidate137x932=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule137x932 {a d : ℕ} (ac : a<137) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 7457≤d) (hi : d<8481) (big : 4578170<a*137*d) (mod : (a*137*d)%16=1) : Excludes (a*137*d) (a*137*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup137 ac ap am
  apply at_band pass137x932 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<932+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
