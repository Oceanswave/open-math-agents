import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x119 : List ℕ := [408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x119 : band asFor641 middle641 119 candidate641x119=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x119 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 953≤d) (hi : d<1105) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x119 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<119+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
