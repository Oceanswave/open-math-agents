import TightSetup1153
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1153x157 : List ℕ := [3, 5, 19, 3, 1369761798, 1228855626, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1153x157 : band asFor1153 middle1153 157 candidate1153x157=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1153x157 {a d : ℕ} (ac : a<1153) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1257≤d) (hi : d<1321) (big : 4578170<a*1153*d) (mod : (a*1153*d)%16=1) : Excludes (a*1153*d) (a*1153*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1153 ac ap am
  apply at_band pass1153x157 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<157+8
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
