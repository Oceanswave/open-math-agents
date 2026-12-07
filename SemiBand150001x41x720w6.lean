import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [7, 3, 53, 5, 3, 55494248720]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 720 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x41x720w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 5761≤q) (hi : q<5809) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<720+6
  omega
end PowerfulEuclid.Cube.Primitive
