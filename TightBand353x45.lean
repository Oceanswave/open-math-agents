import TightSetup353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate353x45 : List ℕ := [19, 3, 13, 5, 3, 37850836, 61375292, 3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass353x45 : band asFor353 middle353 45 candidate353x45=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule353x45 {a d : ℕ} (ac : a<353) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 361≤d) (hi : d<649) (big : 4578170<a*353*d) (mod : (a*353*d)%16=1) : Excludes (a*353*d) (a*353*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup353 ac ap am
  apply at_band pass353x45 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<45+36
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
