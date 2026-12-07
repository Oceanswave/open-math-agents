import TightSetup401
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate401x459 : List ℕ := [30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass401x459 : band asFor401 middle401 459 candidate401x459=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule401x459 {a d : ℕ} (ac : a<401) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3673≤d) (hi : d<3793) (big : 4578170<a*401*d) (mod : (a*401*d)%16=1) : Excludes (a*401*d) (a*401*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup401 ac ap am
  apply at_band pass401x459 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<459+15
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
