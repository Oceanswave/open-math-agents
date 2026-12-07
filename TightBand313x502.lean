import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x502 : List ℕ := [3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7, 3, 17, 5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3, 19, 29, 3, 4754155122, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x502 : band asFor313 middle313 502 candidate313x502=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x502 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4017≤d) (hi : d<4353) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x502 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<502+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
