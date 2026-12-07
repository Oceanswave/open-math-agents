import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x276 : List ℕ := [47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x276 : band asFor409 middle409 276 candidate409x276=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x276 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2209≤d) (hi : d<2465) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x276 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<276+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
