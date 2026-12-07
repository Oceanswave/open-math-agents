import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x394 : List ℕ := [3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x394 : band asFor337 middle337 394 candidate337x394=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x394 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3153≤d) (hi : d<3465) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x394 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<394+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
