import TightSetup977
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate977x123 : List ℕ := [5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass977x123 : band asFor977 middle977 123 candidate977x123=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule977x123 {a d : ℕ} (ac : a<977) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 985≤d) (hi : d<1097) (big : 4578170<a*977*d) (mod : (a*977*d)%16=1) : Excludes (a*977*d) (a*977*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup977 ac ap am
  apply at_band pass977x123 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<123+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
