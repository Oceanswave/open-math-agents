import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x166 : List ℕ := [3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x166 : band asFor313 middle313 166 candidate313x166=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x166 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1329≤d) (hi : d<1665) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x166 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<166+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
