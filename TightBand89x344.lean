import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x344 : List ℕ := [14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x344 : band asFor89 middle89 344 candidate89x344=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x344 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2753≤d) (hi : d<3777) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x344 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<344+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
