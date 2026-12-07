import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 13, 17, 3, 23, 7, 3, 11]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨673,143276925⟩ 85 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x673x85 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 673<q) (mod : (673*q)%16=1) (lo : 681≤q) (hi : q<745) : SquareGoal (673*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<85+8
  omega
end PowerfulEuclid.Cube.Primitive
