import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x78 : List ℕ := [5, 3, 148549504, 11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x78 : band asFor617 middle617 78 candidate617x78=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x78 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 625≤d) (hi : d<785) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x78 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<78+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
