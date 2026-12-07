import TightSetup977
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate977x179 : List ℕ := [1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass977x179 : band asFor977 middle977 179 candidate977x179=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule977x179 {a d : ℕ} (ac : a<977) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1433≤d) (hi : d<1545) (big : 4578170<a*977*d) (mod : (a*977*d)%16=1) : Excludes (a*977*d) (a*977*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup977 ac ap am
  apply at_band pass977x179 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<179+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
