import TightSetup97
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate97x1090 : List ℕ := [3, 7, 662045392546, 3, 358122803520, 530944312943, 3, 67, 5, 3, 13, 23, 3, 5, 11, 3, 212527755724, 17, 3, 19, 83, 3, 7, 5, 3, 11, 295626989542, 3, 5, 7, 3, 156012329433, 47, 3, 17, 239964808408, 3, 71, 5, 3, 575752701908, 611585009646, 3, 5, 43, 3, 61, 11, 3, 13, 7, 3, 608392444991, 5, 3, 702329370939, 53, 3, 5, 29, 3, 247538487576, 13, 3, 7, 607286079291, 3, 353130058861, 5, 3, 463409804227, 7, 3, 5, 67, 3, 19, 298648947785, 3, 47, 11, 3, 609824650737, 5, 3, 7, 97, 3, 5, 27256130599, 3, 11, 7, 3, 807282661048, 19, 3, 807601377724, 5, 3, 615657284804, 13, 3, 5, 41, 3, 7, 61, 3, 53, 269973789506, 3, 59, 5, 3, 31, 680649869161, 3, 5, 17, 3, 894552792575, 308583061921, 3, 11, 184187253400, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass97x1090 : band asFor97 middle97 1090 candidate97x1090=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule97x1090 {a d : ℕ} (ac : a<97) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 8721≤d) (hi : d<9745) (big : 4578170<a*97*d) (mod : (a*97*d)%16=1) : Excludes (a*97*d) (a*97*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup97 ac ap am
  apply at_band pass97x1090 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1090+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
