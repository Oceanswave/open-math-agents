import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x334 : List ℕ := [3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x334 : band asFor313 middle313 334 candidate313x334=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x334 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2673≤d) (hi : d<3009) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x334 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<334+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
