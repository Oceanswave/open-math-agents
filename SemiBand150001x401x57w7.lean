import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [30275086, 3, 11, 13, 3, 7, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨401,37850836⟩ 57 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x401x57w7 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 401<q) (mod : (401*q)%16=1) (lo : 457≤q) (hi : q<513) : SquareGoal (401*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<57+7
  omega
end PowerfulEuclid.Cube.Primitive
