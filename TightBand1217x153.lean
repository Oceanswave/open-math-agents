import TightSetup1217
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1217x153 : List ℕ := [5, 3, 17, 1002032394]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1217x153 : band asFor1217 middle1217 153 candidate1217x153=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1217x153 {a d : ℕ} (ac : a<1217) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1225≤d) (hi : d<1257) (big : 4578170<a*1217*d) (mod : (a*1217*d)%16=1) : Excludes (a*1217*d) (a*1217*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1217 ac ap am
  apply at_band pass1217x153 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<153+4
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
