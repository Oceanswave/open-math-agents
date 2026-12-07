import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨241,470221⟩ 772 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x241x772 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 6177≤q) (hi : q<6313) : SquareGoal (241*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<772+17
  omega
end PowerfulEuclid.Cube.Primitive
