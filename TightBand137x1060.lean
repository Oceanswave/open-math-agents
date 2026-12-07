import TightSetup137
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate137x1060 : List ℕ := [3, 13, 29, 3, 74231384828, 153448186703, 3, 406030294290, 5, 3, 7, 11, 3, 5, 13, 3, 119281096065, 7, 3, 89, 445736270252, 3, 11, 5, 3, 319272663296, 587592967356, 3, 5, 564628563794, 3, 7, 662045392546, 3, 358122803520, 530944312943, 3, 67, 5, 3, 13, 23, 3, 5, 11, 3, 212527755724, 17, 3, 19, 83, 3, 7, 5, 3, 11, 295626989542, 3, 5, 7, 3, 156012329433, 47, 3, 17, 239964808408, 3, 71, 5, 3, 575752701908, 611585009646, 3, 5, 43, 3, 61, 11, 3, 13, 7, 3, 608392444991, 5, 3, 702329370939, 53, 3, 5, 29, 3, 247538487576, 13, 3, 7, 607286079291, 3, 353130058861, 5, 3, 463409804227, 7, 3, 5, 67, 3, 19, 298648947785, 3, 47, 11, 3, 609824650737, 5, 3, 7, 97, 3, 5, 27256130599, 3, 11, 7, 3, 807282661048, 19, 3, 807601377724]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass137x1060 : band asFor137 middle137 1060 candidate137x1060=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule137x1060 {a d : ℕ} (ac : a<137) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 8481≤d) (hi : d<9505) (big : 4578170<a*137*d) (mod : (a*137*d)%16=1) : Excludes (a*137*d) (a*137*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup137 ac ap am
  apply at_band pass137x1060 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1060+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
