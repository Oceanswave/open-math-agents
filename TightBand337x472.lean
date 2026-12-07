import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x472 : List ℕ := [3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x472 : band asFor337 middle337 472 candidate337x472=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x472 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3777≤d) (hi : d<4089) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x472 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<472+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
