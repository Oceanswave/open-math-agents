import TightSetup1201
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1201x151 : List ℕ := [3, 336311035, 5, 3, 17, 1002032394, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1201x151 : band asFor1201 middle1201 151 candidate1201x151=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1201x151 {a d : ℕ} (ac : a<1201) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1209≤d) (hi : d<1273) (big : 4578170<a*1201*d) (mod : (a*1201*d)%16=1) : Excludes (a*1201*d) (a*1201*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1201 ac ap am
  apply at_band pass1201x151 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<151+8
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
