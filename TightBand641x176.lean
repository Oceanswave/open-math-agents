import TightSetup641
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate641x176 : List ℕ := [1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass641x176 : band asFor641 middle641 176 candidate641x176=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule641x176 {a d : ℕ} (ac : a<641) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1409≤d) (hi : d<1561) (big : 4578170<a*641*d) (mod : (a*641*d)%16=1) : Excludes (a*641*d) (a*641*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup641 ac ap am
  apply at_band pass641x176 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<176+19
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
