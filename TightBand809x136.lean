import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x136 : List ℕ := [3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x136 : band asFor809 middle809 136 candidate809x136=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x136 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1089≤d) (hi : d<1225) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x136 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<136+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
