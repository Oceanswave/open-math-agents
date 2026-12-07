import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [54386358, 3, 408870199, 31, 3, 561203894, 5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374, 7, 3, 19, 5, 3, 3032254383, 356257714, 3, 5, 23]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨929,447880861⟩ 117 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x929x117 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 929<q) (mod : (929*q)%16=1) (lo : 937≤q) (hi : q<1641) : SquareGoal (929*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<117+88
  omega
end PowerfulEuclid.Cube.Primitive
