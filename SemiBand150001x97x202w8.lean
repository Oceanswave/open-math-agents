import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 23, 3, 17, 424957773, 3, 7]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨97,391944⟩ 202 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x97x202w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 1617≤q) (hi : q<1681) : SquareGoal (97*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<202+8
  omega
end PowerfulEuclid.Cube.Primitive
