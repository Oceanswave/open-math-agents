import TightSetup953
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate953x176 : List ℕ := [1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass953x176 : band asFor953 middle953 176 candidate953x176=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule953x176 {a d : ℕ} (ac : a<953) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1409≤d) (hi : d<1521) (big : 4578170<a*953*d) (mod : (a*953*d)%16=1) : Excludes (a*953*d) (a*953*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup953 ac ap am
  apply at_band pass953x176 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<176+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
