import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 3, 7970573, 23, 3, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨457,30275086⟩ 63 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x457x63w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 457<q) (mod : (457*q)%16=1) (lo : 505≤q) (hi : q<553) : SquareGoal (457*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<63+6
  omega
end PowerfulEuclid.Cube.Primitive
