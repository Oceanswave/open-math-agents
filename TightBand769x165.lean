import TightSetup769
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate769x165 : List ℕ := [1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass769x165 : band asFor769 middle769 165 candidate769x165=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule769x165 {a d : ℕ} (ac : a<769) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1321≤d) (hi : d<1457) (big : 4578170<a*769*d) (mod : (a*769*d)%16=1) : Excludes (a*769*d) (a*769*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup769 ac ap am
  apply at_band pass769x165 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<165+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
