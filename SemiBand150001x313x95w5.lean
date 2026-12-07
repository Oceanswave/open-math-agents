import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [111519358, 178618110, 3, 5, 13]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨313,17624592⟩ 95 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x313x95w5 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 313<q) (mod : (313*q)%16=1) (lo : 761≤q) (hi : q<801) : SquareGoal (313*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<95+5
  omega
end PowerfulEuclid.Cube.Primitive
