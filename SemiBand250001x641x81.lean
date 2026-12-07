import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [11, 3, 5, 143276925, 3, 13, 17, 3, 23, 7, 3, 11, 5, 3, 111519358, 178618110, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨641,148549504⟩ 81 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x641x81 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 641<q) (mod : (641*q)%16=1) (lo : 649≤q) (hi : q<785) : SquareGoal (641*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<81+17
  omega
end PowerfulEuclid.Cube.Primitive
