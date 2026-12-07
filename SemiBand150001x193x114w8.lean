import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [11, 3, 447880861, 54386358, 3, 408870199, 31, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨193,1048998⟩ 114 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x193x114w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 193<q) (mod : (193*q)%16=1) (lo : 913≤q) (hi : q<977) : SquareGoal (193*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<114+8
  omega
end PowerfulEuclid.Cube.Primitive
