import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x550 : List ℕ := [3, 9258061597, 7, 3, 11, 46014962981, 3, 29648458307, 5, 3, 36093871191, 67, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x550 : band asFor337 middle337 550 candidate337x550=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x550 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4401≤d) (hi : d<4513) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x550 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<550+14
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
