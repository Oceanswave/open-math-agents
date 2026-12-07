import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [166244371977, 341577356866, 3, 562255953618, 101, 3, 17, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 1271 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x17x1271w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 10169≤q) (hi : q<10233) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1271+8
  omega
end PowerfulEuclid.Cube.Primitive
