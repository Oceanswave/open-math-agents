import TightSetup977
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate977x193 : List ℕ := [3, 3099759374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass977x193 : band asFor977 middle977 193 candidate977x193=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule977x193 {a d : ℕ} (ac : a<977) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1545≤d) (hi : d<1561) (big : 4578170<a*977*d) (mod : (a*977*d)%16=1) : Excludes (a*977*d) (a*977*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup977 ac ap am
  apply at_band pass977x193 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<193+2
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
