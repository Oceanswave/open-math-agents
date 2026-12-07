import TightSetup89
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate89x216 : List ℕ := [7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass89x216 : band asFor89 middle89 216 candidate89x216=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule89x216 {a d : ℕ} (ac : a<89) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1729≤d) (hi : d<2753) (big : 4578170<a*89*d) (mod : (a*89*d)%16=1) : Excludes (a*89*d) (a*89*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup89 ac ap am
  apply at_band pass89x216 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<216+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
