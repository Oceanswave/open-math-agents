import TightSetup233
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate233x158 : List ℕ := [5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667, 3, 5, 5373482832, 3, 8775063953, 5948775183, 3, 6059999827, 381074727, 3, 7, 5, 3, 31, 47, 3, 5, 7, 3, 13, 37, 3, 7627505635, 8431783856]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass233x158 : band asFor233 middle233 158 candidate233x158=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule233x158 {a d : ℕ} (ac : a<233) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 1265≤d) (hi : d<2289) (big : 4578170<a*233*d) (mod : (a*233*d)%16=1) : Excludes (a*233*d) (a*233*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup233 ac ap am
  apply at_band pass233x158 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<158+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
