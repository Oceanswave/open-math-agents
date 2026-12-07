import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x959 : List ℕ := [346330338914, 330757180067, 3, 43, 5, 3, 7, 59, 3, 5, 111726028859, 3, 17, 7, 3, 429843335438, 29, 3, 133135132924, 5, 3, 110766456168, 47, 3, 5, 334487210030, 3, 7, 53, 3, 41, 89, 3, 478722651832, 5, 3, 19, 13, 3, 5, 49839873574, 3, 400403141358, 307326145980, 3, 29, 11, 3, 7, 5, 3, 279498215048, 323975231182, 3, 5, 7, 3, 11, 79, 3, 31, 14023875170, 3, 13, 5, 3, 59, 406067943118, 3, 5, 367621979731, 3, 73, 23, 3, 137189146163, 7, 3, 176204347054, 5, 3, 53, 486896762465, 3, 5, 135100486274, 3, 78336708875, 575236057718, 3, 7, 31, 3, 19, 5, 3, 23, 7, 3, 5, 37, 3, 13, 29, 3, 74231384828, 153448186703, 3, 406030294290, 5, 3, 7, 11, 3, 5, 13, 3, 119281096065, 7, 3, 89, 445736270252, 3, 11, 5, 3, 319272663296, 587592967356]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x959 : band asFor73 middle73 959 candidate73x959=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x959 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 7673≤d) (hi : d<8697) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x959 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<959+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
