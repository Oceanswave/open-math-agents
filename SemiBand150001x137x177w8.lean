import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [13, 3, 1962672283, 11, 3, 31, 5, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨137,1992655⟩ 177 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x137x177w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1417≤q) (hi : q<1481) : SquareGoal (137*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<177+8
  omega
end PowerfulEuclid.Cube.Primitive
