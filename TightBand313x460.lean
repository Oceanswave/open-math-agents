import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x460 : List ℕ := [3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x460 : band asFor313 middle313 460 candidate313x460=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x460 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3681≤d) (hi : d<4017) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x460 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<460+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
