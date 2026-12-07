import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x1368 : List ℕ := [5, 3, 97, 7, 3, 5, 443088658824, 3, 101, 23, 3, 11, 61, 3, 860343461513, 5, 3, 7, 13, 3, 5, 1329731155459, 3, 31, 7, 3, 19, 277132672545, 3, 836742740734, 5, 3, 23, 11, 3, 5, 47, 3, 7, 1255650641972, 3, 219163120046, 29, 3, 11, 5, 3, 1093094234637, 352894428880, 3, 5, 499013768684, 3, 227405204205, 31, 3, 926536823020, 13, 3, 7, 5, 3, 17, 107, 3, 5, 7, 3, 918063739943, 368482759998, 3, 29, 41, 3, 83, 5, 3, 11, 23, 3, 5, 358940254076, 3, 13, 489062762132, 3, 1114175825845, 7, 3, 151825673815, 5, 3, 1079092688386, 521600992714, 3, 5, 13, 3, 37, 11, 3, 7, 19, 3, 1071421273227, 5, 3, 975446411812, 7, 3, 5, 1625103649779, 3, 17, 71, 3, 31, 109, 3, 949662489917, 5, 3, 7, 79, 3, 5, 549996061324, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x1368 : band asFor89 middle89 1368 candidate89x1368=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x1368 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 10945≤d) (hi : d<11969) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x1368 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1368+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
