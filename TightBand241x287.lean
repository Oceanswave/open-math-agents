import TightSetup241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate241x287 : List ℕ := [6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass241x287 : band asFor241 middle241 287 candidate241x287=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule241x287 {a d : ℕ} (ac : a<241) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2297≤d) (hi : d<2745) (big : 4578170<a*241*d) (mod : (a*241*d)%16=1) : Excludes (a*241*d) (a*241*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup241 ac ap am
  apply at_band pass241x287 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<287+56
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
