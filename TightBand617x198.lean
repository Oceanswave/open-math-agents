import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x198 : List ℕ := [5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x198 : band asFor617 middle617 198 candidate617x198=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x198 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1585≤d) (hi : d<1745) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x198 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<198+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
