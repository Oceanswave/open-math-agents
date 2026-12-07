import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 3, 17, 1002032394]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨1217,336311035⟩ 153 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi500001x1217x153 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1217<q) (mod : (1217*q)%16=1) (lo : 1225≤q) (hi : q<1257) : SquareGoal (1217*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<153+4
  omega
end PowerfulEuclid.Cube.Primitive
