import TightSetup809
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate809x170 : List ℕ := [455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass809x170 : band asFor809 middle809 170 candidate809x170=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule809x170 {a d : ℕ} (ac : a<809) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1361≤d) (hi : d<1497) (big : 4578170<a*809*d) (mod : (a*809*d)%16=1) : Excludes (a*809*d) (a*809*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup809 ac ap am
  apply at_band pass809x170 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<170+17
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
