import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x1112 : List ℕ := [7, 5, 3, 11, 295626989542, 3, 5, 7, 3, 156012329433, 47, 3, 17, 239964808408, 3, 71, 5, 3, 575752701908, 611585009646, 3, 5, 43, 3, 61, 11, 3, 13, 7, 3, 608392444991, 5, 3, 702329370939, 53, 3, 5, 29, 3, 247538487576, 13, 3, 7, 607286079291, 3, 353130058861, 5, 3, 463409804227, 7, 3, 5, 67, 3, 19, 298648947785, 3, 47, 11, 3, 609824650737, 5, 3, 7, 97, 3, 5, 27256130599, 3, 11, 7, 3, 807282661048, 19, 3, 807601377724, 5, 3, 615657284804, 13, 3, 5, 41, 3, 7, 61, 3, 53, 269973789506, 3, 59, 5, 3, 31, 680649869161, 3, 5, 17, 3, 894552792575, 308583061921, 3, 11, 184187253400, 3, 7, 5, 3, 43, 520059222827, 3, 5, 7, 3, 17, 771354467126, 3, 304336402154, 13, 3, 453333951630, 5, 3, 41, 11, 3, 5, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x1112 : band asFor89 middle89 1112 candidate89x1112=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x1112 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 8897≤d) (hi : d<9921) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x1112 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1112+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
