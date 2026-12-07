import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x984 : List ℕ := [334487210030, 3, 7, 53, 3, 41, 89, 3, 478722651832, 5, 3, 19, 13, 3, 5, 49839873574, 3, 400403141358, 307326145980, 3, 29, 11, 3, 7, 5, 3, 279498215048, 323975231182, 3, 5, 7, 3, 11, 79, 3, 31, 14023875170, 3, 13, 5, 3, 59, 406067943118, 3, 5, 367621979731, 3, 73, 23, 3, 137189146163, 7, 3, 176204347054, 5, 3, 53, 486896762465, 3, 5, 135100486274, 3, 78336708875, 575236057718, 3, 7, 31, 3, 19, 5, 3, 23, 7, 3, 5, 37, 3, 13, 29, 3, 74231384828, 153448186703, 3, 406030294290, 5, 3, 7, 11, 3, 5, 13, 3, 119281096065, 7, 3, 89, 445736270252, 3, 11, 5, 3, 319272663296, 587592967356, 3, 5, 564628563794, 3, 7, 662045392546, 3, 358122803520, 530944312943, 3, 67, 5, 3, 13, 23, 3, 5, 11, 3, 212527755724, 17, 3, 19, 83, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x984 : band asFor89 middle89 984 candidate89x984=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x984 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 7873≤d) (hi : d<8897) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x984 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<984+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
