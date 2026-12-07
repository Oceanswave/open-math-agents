import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x433 : List ℕ := [3, 23, 59, 3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427, 13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x433 : band asFor337 middle337 433 candidate337x433=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x433 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3465≤d) (hi : d<3777) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x433 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<433+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
