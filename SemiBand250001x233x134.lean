import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23, 3, 17, 424957773, 3, 7, 41, 3, 4611300817, 5, 3, 4296762418, 7, 3, 5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905, 3, 23, 5, 3, 7, 43, 3, 5, 5589426984, 3, 6111234156, 7, 3, 2948972681, 17, 3, 13, 5, 3, 37, 11, 3, 5, 4117993364, 3, 7, 6112578572, 3, 19, 13, 3, 11, 5, 3, 4400142450, 4895259667]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨233,1620736⟩ 134 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x233x134 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 1073≤q) (hi : q<2097) : SquareGoal (233*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<134+128
  omega
end PowerfulEuclid.Cube.Primitive
