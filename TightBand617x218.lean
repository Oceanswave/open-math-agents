import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x218 : List ℕ := [5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x218 : band asFor617 middle617 218 candidate617x218=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x218 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1745≤d) (hi : d<1905) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x218 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<218+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
