import TightSetup313
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate313x250 : List ℕ := [3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass313x250 : band asFor313 middle313 250 candidate313x250=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule313x250 {a d : ℕ} (ac : a<313) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2001≤d) (hi : d<2337) (big : 4578170<a*313*d) (mod : (a*313*d)%16=1) : Excludes (a*313*d) (a*313*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup313 ac ap am
  apply at_band pass313x250 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<250+42
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
