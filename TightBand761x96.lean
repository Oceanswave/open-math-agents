import TightSetup761
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate761x96 : List ℕ := [178618110, 3, 5, 13, 3, 208395403, 19, 3, 7, 29, 3, 311671858, 5, 3, 19800256, 7, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass761x96 : band asFor761 middle761 96 candidate761x96=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule761x96 {a d : ℕ} (ac : a<761) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 769≤d) (hi : d<913) (big : 4578170<a*761*d) (mod : (a*761*d)%16=1) : Excludes (a*761*d) (a*761*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup761 ac ap am
  apply at_band pass761x96 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<96+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
