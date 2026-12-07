import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x1496 : List ℕ := [264664779867, 7, 3, 67, 11, 3, 61, 5, 3, 320114731029, 539569394459, 3, 5, 1378948122284, 3, 7, 1696470584683, 3, 63466825984, 17, 3, 53, 5, 3, 1498983566266, 43, 3, 5, 89, 3, 29, 19, 3, 13, 1056597330277, 3, 7, 5, 3, 1560486508947, 1033022982822, 3, 5, 7, 3, 1592943671299, 13, 3, 11, 47, 3, 792217039464, 5, 3, 885228838345, 5217785183, 3, 5, 1252311763975, 3, 59, 17667340137, 3, 393657337117, 7, 3, 1176227323329, 5, 3, 19, 11, 3, 5, 1764435882254, 3, 394174021889, 615555756314, 3, 7, 786514805193, 3, 11, 5, 3, 880119325281, 7, 3, 5, 19, 3, 534987495106, 97918111024, 3, 1615045601713, 1671525178584, 3, 47, 5, 3, 7, 113, 3, 5, 11, 3, 1561590672238, 7, 3, 41, 1546094237298, 3, 13, 5, 3, 11, 934413555595, 3, 5, 37, 3, 7, 17, 3, 5899650414, 13, 3, 19, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x1496 : band asFor89 middle89 1496 candidate89x1496=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x1496 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 11969≤d) (hi : d<12993) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x1496 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1496+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
