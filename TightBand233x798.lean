import TightSetup233
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate233x798 : List ℕ := [5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3, 73, 5, 3, 271804416108]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass233x798 : band asFor233 middle233 798 candidate233x798=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule233x798 {a d : ℕ} (ac : a<233) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 6385≤d) (hi : d<6529) (big : 4578170<a*233*d) (mod : (a*233*d)%16=1) : Excludes (a*233*d) (a*233*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup233 ac ap am
  apply at_band pass233x798 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<798+18
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
