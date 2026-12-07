import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [30275086, 3, 11, 13, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨353,12280447⟩ 57 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x353x57w5 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 353<q) (mod : (353*q)%16=1) (lo : 457≤q) (hi : q<497) : SquareGoal (353*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<57+5
  omega
end PowerfulEuclid.Cube.Primitive
