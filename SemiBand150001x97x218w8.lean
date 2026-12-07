import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 4672292126, 3, 29, 4614323569, 3, 11, 3457165905]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨97,391944⟩ 218 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x97x218w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 1745≤q) (hi : q<1809) : SquareGoal (97*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<218+8
  omega
end PowerfulEuclid.Cube.Primitive
