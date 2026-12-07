import TightSetup257
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate257x237 : List ℕ := [7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass257x237 : band asFor257 middle257 237 candidate257x237=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule257x237 {a d : ℕ} (ac : a<257) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1897≤d) (hi : d<2305) (big : 4578170<a*257*d) (mod : (a*257*d)%16=1) : Excludes (a*257*d) (a*257*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup257 ac ap am
  apply at_band pass257x237 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<237+51
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
