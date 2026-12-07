import TightSetup409
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate409x52 : List ℕ := [3, 5, 37219735, 3, 64726166, 30275086, 3, 11, 13, 3, 7, 5, 3, 7970573, 23, 3, 5, 7, 3, 117638182, 41787885, 3, 165369709, 35876153, 3, 192585305, 5, 3, 148549504, 11, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass409x52 : band asFor409 middle409 52 candidate409x52=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule409x52 {a d : ℕ} (ac : a<409) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 417≤d) (hi : d<673) (big : 4578170<a*409*d) (mod : (a*409*d)%16=1) : Excludes (a*409*d) (a*409*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup409 ac ap am
  apply at_band pass409x52 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<52+32
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
