import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x153 : List ℕ := [5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x153 : band asFor401 middle401 153 candidate401x153=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x153 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1225≤d) (hi : d<1497) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x153 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<153+34
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
