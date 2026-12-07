import TightSetup281
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate281x404 : List ℕ := [53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59, 3, 13, 5, 3, 7, 28552589788, 3, 5, 11, 3, 43, 7, 3, 36682792427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass281x404 : band asFor281 middle281 404 candidate281x404=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule281x404 {a d : ℕ} (ac : a<281) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3233≤d) (hi : d<3601) (big : 4578170<a*281*d) (mod : (a*281*d)%16=1) : Excludes (a*281*d) (a*281*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup281 ac ap am
  apply at_band pass281x404 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<404+46
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
