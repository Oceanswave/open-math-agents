import TightSetup241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate241x567 : List ℕ := [13, 3, 29, 68000381689, 3, 23, 5, 3, 43, 11, 3, 5, 41, 3, 2122228783, 16478757056, 3, 86218222387, 31, 3, 7, 5, 3, 89111351754, 100413825589, 3, 5, 7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass241x567 : band asFor241 middle241 567 candidate241x567=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule241x567 {a d : ℕ} (ac : a<241) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4537≤d) (hi : d<4985) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup241 ac ap am
  apply at_band pass241x567 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<567+56
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
