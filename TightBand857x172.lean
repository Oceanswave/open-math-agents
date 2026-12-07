import TightSetup857
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate857x172 : List ℕ := [3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass857x172 : band asFor857 middle857 172 candidate857x172=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule857x172 {a d : ℕ} (ac : a<857) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1377≤d) (hi : d<1505) (big : 4578170<a*857*d) (mod : (a*857*d)%16=1) : Excludes (a*857*d) (a*857*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup857 ac ap am
  apply at_band pass857x172 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<172+16
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
