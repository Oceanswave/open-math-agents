import TightSetup1193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1193x150 : List ℕ := [1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1193x150 : band asFor1193 middle1193 150 candidate1193x150=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1193x150 {a d : ℕ} (ac : a<1193) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1201≤d) (hi : d<1281) (big : 4578170<a*1193*d) (mod : (a*1193*d)%16=1) : Excludes (a*1193*d) (a*1193*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1193 ac ap am
  apply at_band pass1193x150 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<150+10
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
