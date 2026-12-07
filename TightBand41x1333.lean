import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x1333 : List ℕ := [3, 13, 11, 3, 19, 5, 3, 71, 625458316131, 3, 5, 414474363427, 3, 11, 13, 3, 43, 7, 3, 29, 5, 3, 37, 19, 3, 5, 83, 3, 490662256208, 17, 3, 7, 67, 3, 576440790564, 5, 3, 97, 7, 3, 5, 443088658824, 3, 101, 23, 3, 11, 61, 3, 860343461513, 5, 3, 7, 13, 3, 5, 1329731155459, 3, 31, 7, 3, 19, 277132672545, 3, 836742740734, 5, 3, 23, 11, 3, 5, 47, 3, 7, 1255650641972, 3, 219163120046, 29, 3, 11, 5, 3, 1093094234637, 352894428880, 3, 5, 499013768684, 3, 227405204205, 31, 3, 926536823020, 13, 3, 7, 5, 3, 17, 107, 3, 5, 7, 3, 918063739943, 368482759998, 3, 29, 41, 3, 83, 5, 3, 11, 23, 3, 5, 358940254076, 3, 13, 489062762132, 3, 1114175825845, 7, 3, 151825673815, 5, 3, 1079092688386]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x1333 : band asFor41 middle41 1333 candidate41x1333=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x1333 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 10665≤d) (hi : d<11689) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x1333 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<1333+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
