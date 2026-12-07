import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x157 : List ℕ := [3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x157 : band asFor641 middle641 157 candidate641x157=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x157 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1257≤d) (hi : d<1409) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x157 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<157+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
