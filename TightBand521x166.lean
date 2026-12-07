import TightSetup521
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate521x166 : List ℕ := [3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass521x166 : band asFor521 middle521 166 candidate521x166=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule521x166 {a d : ℕ} (ac : a<521) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1329≤d) (hi : d<1529) (big : 4578170<a*521*d) (mod : (a*521*d)%16=1) : Excludes (a*521*d) (a*521*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup521 ac ap am
  apply at_band pass521x166 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<166+25
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
