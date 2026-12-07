import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x278 : List ℕ := [5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x278 : band asFor617 middle617 278 candidate617x278=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x278 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2225≤d) (hi : d<2385) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x278 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<278+20
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
