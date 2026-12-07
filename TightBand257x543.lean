import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x543 : List ℕ := [5, 3, 7, 17, 3, 5, 23, 3, 9258061597, 7, 3, 11, 46014962981, 3, 29648458307, 5, 3, 36093871191, 67, 3, 5, 71149794138, 3, 7, 13, 3, 29, 68000381689, 3, 23, 5, 3, 43, 11, 3, 5, 41, 3, 2122228783, 16478757056, 3, 86218222387, 31, 3, 7, 5, 3, 89111351754, 100413825589, 3, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x543 : band asFor257 middle257 543 candidate257x543=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x543 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 4345≤d) (hi : d<4753) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x543 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<543+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
