import TightSetup137
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate137x164 : List ℕ := [13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass137x164 : band asFor137 middle137 164 candidate137x164=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule137x164 {a d : ℕ} (ac : a<137) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1313≤d) (hi : d<2337) (big : 4578170<a*137*d) (mod : (a*137*d)%16=1) : Excludes (a*137*d) (a*137*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup137 ac ap am
  apply at_band pass137x164 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<164+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
