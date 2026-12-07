import TightSetup977
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate977x165 : List ℕ := [1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass977x165 : band asFor977 middle977 165 candidate977x165=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule977x165 {a d : ℕ} (ac : a<977) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1321≤d) (hi : d<1433) (big : 4578170<a*977*d) (mod : (a*977*d)%16=1) : Excludes (a*977*d) (a*977*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup977 ac ap am
  apply at_band pass977x165 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<165+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
