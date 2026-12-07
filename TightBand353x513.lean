import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x513 : List ℕ := [5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x513 : band asFor353 middle353 513 candidate353x513=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x513 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4105≤d) (hi : d<4313) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x513 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<513+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
