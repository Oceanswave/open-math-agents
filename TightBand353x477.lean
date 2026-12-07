import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x477 : List ℕ := [11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x477 : band asFor353 middle353 477 candidate353x477=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x477 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3817≤d) (hi : d<4105) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x477 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<477+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
