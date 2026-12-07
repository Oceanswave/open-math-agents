import TightSetup457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate457x214 : List ℕ := [3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass457x214 : band asFor457 middle457 214 candidate457x214=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule457x214 {a d : ℕ} (ac : a<457) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1713≤d) (hi : d<1921) (big : 4578170<a*457*d) (mod : (a*457*d)%16=1) : Excludes (a*457*d) (a*457*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup457 ac ap am
  apply at_band pass457x214 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<214+26
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
