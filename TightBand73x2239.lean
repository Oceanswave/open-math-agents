import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x2239 : List ℕ := [3, 2539065833004, 4918449165444, 3, 5, 13, 3, 7, 1522607710864, 3, 19, 47, 3, 43, 5, 3, 2977824289059, 574394974374, 3, 5, 11, 3, 2052697178303, 4114720283929, 3, 59, 2443556801219, 3, 7, 5, 3, 11, 569250306278, 3, 5, 7, 3, 131, 5824672483802, 3, 3598989485137, 17, 3, 4555016465780, 5, 3, 101, 1435193375117, 3, 5, 2624827420074, 3, 5420842055745, 11, 3, 1120126391606, 7, 3, 17, 5, 3, 1569772625868, 41, 3, 5, 6255284024053, 3, 19, 1181141648216, 3, 7, 3290670962766, 3, 53, 5, 3, 4185101773135, 7, 3, 5, 237214639698, 3, 31, 13, 3, 3101645678112, 11, 3, 4625480984166, 5, 3, 7, 17, 3, 5, 71, 3, 11, 7, 3, 2147003136664, 97, 3, 41, 5, 3, 73, 137, 3, 5, 4571382998798, 3, 7, 31, 3, 37, 83, 3, 109, 5, 3, 79, 13, 3, 5, 378987847603, 3, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x2239 : band asFor73 middle73 2239 candidate73x2239=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x2239 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 17913≤d) (hi : d<18937) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x2239 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2239+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
