import TightSetup337
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate337x199 : List ℕ := [3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass337x199 : band asFor337 middle337 199 candidate337x199=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule337x199 {a d : ℕ} (ac : a<337) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1593≤d) (hi : d<1905) (big : 4578170<a*337*d) (mod : (a*337*d)%16=1) : Excludes (a*337*d) (a*337*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup337 ac ap am
  apply at_band pass337x199 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<199+39
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
