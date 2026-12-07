import TightSetup577
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate577x119 : List ℕ := [408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass577x119 : band asFor577 middle577 119 candidate577x119=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule577x119 {a d : ℕ} (ac : a<577) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 953≤d) (hi : d<1137) (big : 4578170<a*577*d) (mod : (a*577*d)%16=1) : Excludes (a*577*d) (a*577*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup577 ac ap am
  apply at_band pass577x119 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<119+23
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
