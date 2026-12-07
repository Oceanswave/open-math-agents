import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3381 : List ℕ := [11, 3, 5, 8365095994991, 3, 103, 7, 3, 19, 37, 3, 11, 5, 3, 157, 101, 3, 5, 71, 3, 7, 17, 3, 113, 16095515799758, 3, 97, 5, 3, 17238706850010, 29, 3, 5, 11, 3, 8865766352413, 14504673687124, 3, 17, 15214584836587, 3, 7, 5, 3, 11, 15625679656267, 3, 5, 7, 3, 16102801884675, 4993867558964, 3, 83, 17561036275544, 3, 31, 5, 3, 13, 11081454210950, 3, 5, 59, 3, 19, 11, 3, 41, 7, 3, 6859178656021, 5, 3, 131, 43, 3, 5, 12707694717446, 3, 17674876773625, 9158955395252, 3, 7, 19, 3, 13783229828429, 5, 3, 17, 7, 3, 5, 20839429944589, 3, 4328926660967, 9567511577572, 3, 13, 11, 3, 89, 5, 3, 7, 167, 3, 5, 103, 3, 11, 7, 3, 5029877837567, 15360813084736, 3, 101, 5, 3, 15380130069204, 37, 3, 5, 17, 3, 7, 5545093296853, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3381 : band asFor41 middle41 3381 candidate41x3381=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3381 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 27049≤d) (hi : d<28073) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3381 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3381+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
