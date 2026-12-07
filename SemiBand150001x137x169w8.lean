import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 455951446, 37, 3, 5, 7, 3, 1502178651]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨137,1992655⟩ 169 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x137x169w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1353≤q) (hi : q<1417) : SquareGoal (137*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<169+8
  omega
end PowerfulEuclid.Cube.Primitive
