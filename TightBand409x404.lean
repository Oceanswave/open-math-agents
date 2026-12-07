import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x404 : List ℕ := [53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5, 3, 19, 7, 3, 5, 28485576789, 3, 34400426974, 14240200568, 3, 23, 59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x404 : band asFor409 middle409 404 candidate409x404=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x404 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3233≤d) (hi : d<3489) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x404 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<404+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
