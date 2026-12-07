import TightSetup593
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate593x273 : List ℕ := [5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass593x273 : band asFor593 middle593 273 candidate593x273=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule593x273 {a d : ℕ} (ac : a<593) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2185≤d) (hi : d<2361) (big : 4578170<a*593*d) (mod : (a*593*d)%16=1) : Excludes (a*593*d) (a*593*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup593 ac ap am
  apply at_band pass593x273 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<273+22
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
