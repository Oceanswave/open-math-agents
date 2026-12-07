import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x240 : List ℕ := [17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x240 : band asFor761 middle761 240 candidate761x240=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x240 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1921≤d) (hi : d<2001) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x240 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<240+10
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
