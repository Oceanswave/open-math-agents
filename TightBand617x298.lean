import TightSetup617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate617x298 : List ℕ := [3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass617x298 : band asFor617 middle617 298 candidate617x298=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule617x298 {a d : ℕ} (ac : a<617) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2385≤d) (hi : d<2473) (big : 4578170<a*617*d) (mod : (a*617*d)%16=1) : Excludes (a*617*d) (a*617*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup617 ac ap am
  apply at_band pass617x298 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<298+11
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
