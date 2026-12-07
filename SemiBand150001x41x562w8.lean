import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 71149794138, 3, 7, 13, 3, 29]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 562 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x41x562w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 4497≤q) (hi : q<4561) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<562+8
  omega
end PowerfulEuclid.Cube.Primitive
