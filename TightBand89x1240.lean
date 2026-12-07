import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x1240 : List ℕ := [3, 793028258231, 19, 3, 37, 7, 3, 11, 5, 3, 73, 583122274519, 3, 5, 79, 3, 13, 89, 3, 7, 17, 3, 23, 5, 3, 29, 7, 3, 5, 11, 3, 166244371977, 341577356866, 3, 562255953618, 101, 3, 17, 5, 3, 7, 37, 3, 5, 517940011478, 3, 300780182131, 7, 3, 536493810519, 833539251179, 3, 288129442022, 5, 3, 13, 366960416631, 3, 5, 19, 3, 7, 11, 3, 437772878749, 53, 3, 304268563425, 5, 3, 47, 17, 3, 5, 140547607926, 3, 896162503294, 41, 3, 61, 59, 3, 7, 5, 3, 1009344889742, 103, 3, 5, 7, 3, 23, 119480349382, 3, 13, 11, 3, 19, 5, 3, 71, 625458316131, 3, 5, 414474363427, 3, 11, 13, 3, 43, 7, 3, 29, 5, 3, 37, 19, 3, 5, 83, 3, 490662256208, 17, 3, 7, 67, 3, 576440790564]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x1240 : band asFor89 middle89 1240 candidate89x1240=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x1240 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 9921≤d) (hi : d<10945) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x1240 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1240+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
