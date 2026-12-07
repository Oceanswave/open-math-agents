import TightSetup569
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate569x240 : List ℕ := [17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass569x240 : band asFor569 middle569 240 candidate569x240=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule569x240 {a d : ℕ} (ac : a<569) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1921≤d) (hi : d<2113) (big : 4578170<a*569*d) (mod : (a*569*d)%16=1) : Excludes (a*569*d) (a*569*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup569 ac ap am
  apply at_band pass569x240 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<240+24
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
