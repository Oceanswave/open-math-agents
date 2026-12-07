import TightSetup113
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate113x1204 : List ℕ := [3, 31, 680649869161, 3, 5, 17, 3, 894552792575, 308583061921, 3, 11, 184187253400, 3, 7, 5, 3, 43, 520059222827, 3, 5, 7, 3, 17, 771354467126, 3, 304336402154, 13, 3, 453333951630, 5, 3, 41, 11, 3, 5, 23, 3, 793028258231, 19, 3, 37, 7, 3, 11, 5, 3, 73, 583122274519, 3, 5, 79, 3, 13, 89, 3, 7, 17, 3, 23, 5, 3, 29, 7, 3, 5, 11, 3, 166244371977, 341577356866, 3, 562255953618, 101, 3, 17, 5, 3, 7, 37, 3, 5, 517940011478, 3, 300780182131, 7, 3, 536493810519, 833539251179, 3, 288129442022, 5, 3, 13, 366960416631, 3, 5, 19, 3, 7, 11, 3, 437772878749, 53, 3, 304268563425, 5, 3, 47, 17, 3, 5, 140547607926, 3, 896162503294, 41, 3, 61, 59, 3, 7, 5, 3, 1009344889742, 103, 3, 5, 7, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass113x1204 : band asFor113 middle113 1204 candidate113x1204=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule113x1204 {a d : ℕ} (ac : a<113) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 9633≤d) (hi : d<10657) (big : 4578170<a*113*d) (mod : (a*113*d)%16=1) : Excludes (a*113*d) (a*113*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup113 ac ap am
  apply at_band pass113x1204 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1204+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
