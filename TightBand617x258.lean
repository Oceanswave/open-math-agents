import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x258 : List ℕ := [5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x258 : band asFor617 middle617 258 candidate617x258=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x258 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2065≤d) (hi : d<2225) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x258 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<258+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
