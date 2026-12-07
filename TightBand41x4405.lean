import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x4405 : List ℕ := [3, 101, 38722384677934, 3, 7, 25185001863726, 3, 47, 5, 3, 11, 7, 3, 5, 32292148950722, 3, 113, 17, 3, 20131756994019, 20729538482792, 3, 107, 5, 3, 7, 33260530485565, 3, 5, 19, 3, 23, 7, 3, 17, 21365829927465, 3, 12718554730751, 5, 3, 43, 19477653079847, 3, 5, 39683892212810, 3, 7, 44619333144104, 3, 13, 29, 3, 181, 5, 3, 31, 89, 3, 5, 71, 3, 30925353052154, 13, 3, 40751687785092, 11, 3, 7, 5, 3, 114656475683, 10007568658746, 3, 5, 7, 3, 11, 23, 3, 29, 53, 3, 28108889198732, 5, 3, 17, 19, 3, 5, 157, 3, 11704657681826, 40514229813713, 3, 2730611454660, 7, 3, 23391335050211, 5, 3, 23, 13, 3, 5, 23608616824606, 3, 151, 13750684611542, 3, 7, 41, 3, 11196102789530, 5, 3, 6665130480567, 7, 3, 5, 17, 3, 31681189514004, 2669234482235, 3, 19, 32917653829893, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x4405 : band asFor41 middle41 4405 candidate41x4405=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x4405 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 35241≤d) (hi : d<36265) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x4405 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<4405+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
