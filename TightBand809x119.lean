import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x119 : List ℕ := [408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x119 : band asFor809 middle809 119 candidate809x119=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x119 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 953≤d) (hi : d<1089) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x119 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<119+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
