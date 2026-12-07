import TightSetup1129
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1129x154 : List ℕ := [3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1129x154 : band asFor1129 middle1129 154 candidate1129x154=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1129x154 {a d : ℕ} (ac : a<1129) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1233≤d) (hi : d<1329) (big : 4578170<a*1129*d) (mod : (a*1129*d)%16=1) : Excludes (a*1129*d) (a*1129*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1129 ac ap am
  apply at_band pass1129x154 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<154+12
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
