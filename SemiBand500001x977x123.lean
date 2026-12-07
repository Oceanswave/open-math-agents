import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 3, 7, 774624188, 3, 5, 239771465, 3, 503631655, 7, 3, 29, 23, 3, 32470589, 5, 3, 19, 1082183320, 3, 5, 478878826, 3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5, 3, 455951446, 37, 3, 5, 7, 3, 1502178651, 13, 3, 1962672283, 11, 3, 31, 5, 3, 1536068849, 1056900737, 3, 5, 17, 3, 11, 29, 3, 3099759374]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨977,561203894⟩ 123 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi500001x977x123 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 977<q) (mod : (977*q)%16=1) (lo : 985≤q) (hi : q<1561) : SquareGoal (977*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<123+72
  omega
end PowerfulEuclid.Cube.Primitive
