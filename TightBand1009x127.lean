import TightSetup1009
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate1009x127 : List ℕ := [3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass1009x127 : band asFor1009 middle1009 127 candidate1009x127=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule1009x127 {a d : ℕ} (ac : a<1009) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1017≤d) (hi : d<1121) (big : 4578170<a*1009*d) (mod : (a*1009*d)%16=1) : Excludes (a*1009*d) (a*1009*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup1009 ac ap am
  apply at_band pass1009x127 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<127+13
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
