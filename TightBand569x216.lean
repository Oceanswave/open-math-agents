import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x216 : List ℕ := [7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x216 : band asFor569 middle569 216 candidate569x216=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x216 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1729≤d) (hi : d<1921) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x216 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<216+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
