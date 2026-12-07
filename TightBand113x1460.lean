import TightSetup113
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate113x1460 : List ℕ := [1079092688386, 521600992714, 3, 5, 13, 3, 37, 11, 3, 7, 19, 3, 1071421273227, 5, 3, 975446411812, 7, 3, 5, 1625103649779, 3, 17, 71, 3, 31, 109, 3, 949662489917, 5, 3, 7, 79, 3, 5, 549996061324, 3, 264664779867, 7, 3, 67, 11, 3, 61, 5, 3, 320114731029, 539569394459, 3, 5, 1378948122284, 3, 7, 1696470584683, 3, 63466825984, 17, 3, 53, 5, 3, 1498983566266, 43, 3, 5, 89, 3, 29, 19, 3, 13, 1056597330277, 3, 7, 5, 3, 1560486508947, 1033022982822, 3, 5, 7, 3, 1592943671299, 13, 3, 11, 47, 3, 792217039464, 5, 3, 885228838345, 5217785183, 3, 5, 1252311763975, 3, 59, 17667340137, 3, 393657337117, 7, 3, 1176227323329, 5, 3, 19, 11, 3, 5, 1764435882254, 3, 394174021889, 615555756314, 3, 7, 786514805193, 3, 11, 5, 3, 880119325281, 7, 3, 5, 19, 3, 534987495106, 97918111024]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass113x1460 : band asFor113 middle113 1460 candidate113x1460=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule113x1460 {a d : ℕ} (ac : a<113) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 11681≤d) (hi : d<12705) (big : 4578170<a*113*d) (mod : (a*113*d)%16=1) : Excludes (a*113*d) (a*113*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup113 ac ap am
  apply at_band pass113x1460 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1460+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
