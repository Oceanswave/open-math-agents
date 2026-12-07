import TightSetup1049
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1049x158 : List ℕ := [5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1049x158 : band asFor1049 middle1049 158 candidate1049x158=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1049x158 {a d : ℕ} (ac : a<1049) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1265≤d) (hi : d<1369) (big : 4578170<a*1049*d) (mod : (a*1049*d)%16=1) : Excludes (a*1049*d) (a*1049*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1049 ac ap am
  apply at_band pass1049x158 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<158+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
