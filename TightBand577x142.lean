import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x142 : List ℕ := [3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x142 : band asFor577 middle577 142 candidate577x142=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x142 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1137≤d) (hi : d<1321) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x142 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<142+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
