import TightSetup977
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate977x137 : List ℕ := [32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass977x137 : band asFor977 middle977 137 candidate977x137=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule977x137 {a d : ℕ} (ac : a<977) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1097≤d) (hi : d<1209) (big : 4578170<a*977*d) (mod : (a*977*d)%16=1) : Excludes (a*977*d) (a*977*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup977 ac ap am
  apply at_band pass977x137 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<137+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
