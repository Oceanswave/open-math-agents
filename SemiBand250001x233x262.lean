import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 5373482832, 3, 8775063953, 5948775183, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨233,1620736⟩ 262 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x233x262 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 2097≤q) (hi : q<2153) : SquareGoal (233*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<262+7
  omega
end PowerfulEuclid.Cube.Primitive
