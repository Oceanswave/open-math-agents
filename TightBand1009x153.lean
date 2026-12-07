import TightSetup1009
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1009x153 : List ℕ := [5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1009x153 : band asFor1009 middle1009 153 candidate1009x153=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1009x153 {a d : ℕ} (ac : a<1009) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1225≤d) (hi : d<1329) (big : 4578170<a*1009*d) (mod : (a*1009*d)%16=1) : Excludes (a*1009*d) (a*1009*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1009 ac ap am
  apply at_band pass1009x153 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<153+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
