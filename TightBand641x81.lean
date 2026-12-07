import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x81 : List ℕ := [11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3, 5, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x81 : band asFor641 middle641 81 candidate641x81=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x81 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 649≤d) (hi : d<801) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x81 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<81+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
