import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x158 : List ℕ := [5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x158 : band asFor617 middle617 158 candidate617x158=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x158 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1265≤d) (hi : d<1425) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x158 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<158+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
