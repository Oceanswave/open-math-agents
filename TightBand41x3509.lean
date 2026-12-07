import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3509 : List ℕ := [67, 18525613133928, 3, 142193740774, 5, 3, 61, 23, 3, 5, 47, 3, 17, 19, 3, 11, 13488881191663, 3, 7, 5, 3, 31, 13, 3, 5, 7, 3, 6795848017044, 18864997379642, 3, 23, 127, 3, 43, 5, 3, 79, 11, 3, 5, 5333616316439, 3, 6198063099338, 157, 3, 17525258703911, 7, 3, 11, 5, 3, 19, 31, 3, 5, 19397478597588, 3, 47, 16466383247083, 3, 7, 13, 3, 17, 5, 3, 37, 7, 3, 5, 11, 3, 3438989089282, 1619816794932, 3, 53, 23, 3, 21842937735487, 5, 3, 7, 21260680454944, 3, 5, 1303751018673, 3, 13, 7, 3, 13806555490520, 83, 3, 13616063370208, 5, 3, 151, 17, 3, 5, 13, 3, 7, 11, 3, 29, 11402439020266, 3, 19, 5, 3, 13396474649195, 59, 3, 5, 79, 3, 21798889352726, 11411620633100, 3, 11683280128059, 113, 3, 7, 5, 3, 13, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3509 : band asFor41 middle41 3509 candidate41x3509=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3509 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 28073≤d) (hi : d<29097) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3509 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3509+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
