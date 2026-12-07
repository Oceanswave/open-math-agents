import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [1369761798, 1228855626, 3, 13, 1805661319, 3, 7, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨137,1992655⟩ 161 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x137x161w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 137<q) (mod : (137*q)%16=1) (lo : 1289≤q) (hi : q<1353) : SquareGoal (137*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<161+8
  omega
end PowerfulEuclid.Cube.Primitive
