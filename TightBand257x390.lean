import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x390 : List ℕ := [7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x390 : band asFor257 middle257 390 candidate257x390=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x390 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3121≤d) (hi : d<3529) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x390 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<390+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
