import TightSetup1049
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1049x171 : List ℕ := [37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1049x171 : band asFor1049 middle1049 171 candidate1049x171=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1049x171 {a d : ℕ} (ac : a<1049) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1369≤d) (hi : d<1457) (big : 4578170<a*1049*d) (mod : (a*1049*d)%16=1) : Excludes (a*1049*d) (a*1049*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1049 ac ap am
  apply at_band pass1049x171 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<171+11
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
